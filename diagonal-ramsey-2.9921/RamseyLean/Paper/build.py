"""Typeset the manuscript as a standalone PDF."""
from pathlib import Path
from tempfile import TemporaryDirectory
from io import BytesIO
import re,subprocess
from pypdf import PdfReader,PdfWriter
from pypdf.generic import NameObject,Fit
from pypdf.annotations import Link
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
base=Path(__file__).resolve().parent
stem='ramsey-proof'
def header(w,h,num,part):
    memory=BytesIO()
    c=canvas.Canvas(memory,pagesize=(w,h),invariant=1)
    x=61.92
    c.setFillColor(HexColor('#2b4051'))
    if num==1:
        c.setFont('Times-Roman',10)
        c.drawRightString(w-x,26,str(num))
    else:
        tx=c.beginText(x,h-31.8)
        tx.setFont("Times-Roman",8.45)
        tx.setCharSpace(0.92)
        tx.textOut(part.upper())
        tx.setCharSpace(0)
        c.drawText(tx)
        c.setFont("Times-Roman",10.4)
        c.drawRightString(w-x,h-31.8,str(num))
        if num!=2:
            c.setFont("Times-Italic",9.25)
            c.drawRightString(w-x-30,h-31.8,'Contents')
        c.setStrokeColor(HexColor('#8d9ba4'))
        c.setLineWidth(.30)
        c.line(x,h-37.7,w-x,h-37.7)
    c.showPage()
    c.save()
    return PdfReader(BytesIO(memory.getvalue())).pages[0]

def add_symbol_maps(out):
    """Provide searchable Unicode for the relevant Computer Modern symbol and extension slots."""
    from pypdf.generic import DecodedStreamObject
    sy={0:'−',1:'·',2:'×',6:'±',8:'⊕',10:'⊗',14:'∘',16:'≍',18:'⊆',20:'≤',21:'≥',
        22:'≼',23:'≽',24:'∼',26:'⊂',29:'≫',33:'→',35:'↓',49:'∞',50:'∈',54:'\u0338',55:'↦',60:'ℜ',63:'⊥',
        91:'∪',92:'∩',98:'⌊',99:'⌋',100:'⌈',101:'⌉',102:'{',103:'}',104:'⟨',105:'⟩',106:'|',107:'∥',110:'∖',112:'√'}
    sy.update({code:chr(code) for code in range(65,91)})
    ex={0:'(',1:')',2:'[',3:']',12:'|',13:'∥',16:'(',17:')',18:'(',19:')',20:'[',21:']',
        26:'{',27:'}',32:'(',33:')',34:'[',35:']',40:'{',48:'⎛',49:'⎞',
        56:'⎧',57:'⎫',58:'⎩',59:'⎭',60:'⎨',61:'⎬',62:'⎪',64:'⎝',65:'⎠',77:'⨁',78:'⨂',79:'⨂',
        80:'∑',81:'∏',82:'∫',88:'∑',89:'∏',90:'∫',91:'⋃',98:'^',101:'~',104:'[',105:']',
        112:'√',113:'√',115:'√'}
    maps={'CMEX8':ex,'CMEX10':ex,'CMSY10':sy}
    for p in out.pages:
        for font in p['/Resources']['/Font'].values():
            f=font.get_object()
            name=f['/BaseFont'].split('+')[-1]
            if name not in maps or '/ToUnicode' in f:continue
            mapping=maps[name]
            text='/CIDInit /ProcSet findresource begin\n12 dict begin\nbegincmap\n'
            text+=f'/CMapName /{name}-UTF16 def\n/CMapType 2 def\n'
            text+='/CIDSystemInfo << /Registry (Adobe) /Ordering (UCS) /Supplement 0 >> def\n'
            text+='1 begincodespacerange\n<00> <FF>\nendcodespacerange\n'
            text+=f'{len(mapping)} beginbfchar\n'
            text+=''.join(f'<{x:02X}> <{ord(y):04X}>\n' for x,y in sorted(mapping.items()))
            text+='endbfchar\nendcmap\nCMapName currentdict /CMap defineresource pop\nend\nend\n'
            u=DecodedStreamObject()
            u.set_data(text.encode('ascii'))
            f[NameObject('/ToUnicode')]=out._add_object(u)


def build():
    with TemporaryDirectory() as td:
        tmp=Path(td)
        subprocess.run(['tectonic','--keep-logs','--keep-intermediates','--outdir',td,stem+'.tex'],cwd=base,check=True)
        log=(tmp/(stem+'.log')).read_text()
        for x in ('Overfull','undefined references','multiply defined','Missing character'):
            if x in log:raise ValueError(x)
        aux=(tmp/(stem+'.aux')).read_text()
        tex=(base/(stem+'.tex')).read_text()
        sectionmatch=re.findall(r'^\\newlabel\{s(\d+)\}\{\{([0-9]+)\}\{(\d+)\}\{(.*?)\}\{(section\.\d+)\}',aux,flags=re.M)
        assert len(sectionmatch)==58
        titles={}
        for index,k,page,title,dest in sectionmatch:
            assert index==k
            titles[int(index)]=(title,int(page),dest)
        partheads=re.findall(r'^\\PartTitle\{([^}]+)\}\{([^}]+)\}\s*\\section[^\n]*?\\label\{s(\d+)\}',tex,re.M)
        assert len(partheads)==7
        appendix=int(re.search(r'\\newlabel\{R-aggregate\}\{\{A\}\{(\d+)\}',aux)[1])
        literature=re.search(r'\\newlabel\{literature\}\{\{[^}]*\}\{(\d+)\}\{References\}\{([^}]+)\}',aux)
        src=PdfReader(tmp/(stem+'.pdf'))
        dests=src.named_destinations
        out=PdfWriter()
        out.clone_document_from_reader(src)
        del out.root_object['/Outlines']
        out.root_object[NameObject('/PageMode')]=NameObject('/UseNone')
        out.add_metadata({'/Title':'A proposed diagonal Ramsey bound below three',
                          '/Subject':'Research draft on diagonal Ramsey numbers with a computer-assisted finite comparison',
                          '/Keywords':'Ramsey numbers, positive kernels, probability, interval arithmetic'})
        out.add_outline_item('1. The proposed bound',0)
        out.add_outline_item('Contents',1)
        headings={2:'A proposed diagonal Ramsey bound below three',appendix:'Appendix A.  Interpolation on sums of rows'}
        pq={int(s):(roman,title)for roman,title,s in partheads}
        for i in range(2,59):
            title,pageno,dest=titles[i]
            target=dests[dest]
            assert src.get_destination_page_number(target)==pageno-1
            if i in pq:
                roman,t=pq[i]
                headings[pageno]='Part '+roman+'.  '+t
                parent=out.add_outline_item('Part '+roman+'. '+t,pageno-1,bold=True,is_open=False)
            out.add_outline_item(str(i)+'. '+title,pageno-1,parent=parent,fit=Fit.fit_horizontally(top=min(792,float(target.top)+16)))
        out.add_outline_item('Appendix A. Proof of the interpolation lemma',appendix-1)
        out.add_outline_item('References',int(literature[1])-1,fit=Fit.fit_horizontally(top=min(792,float(dests[literature[2]].top)+44)))
        for n,p in enumerate(out.pages,1):
            head=headings.get(n,head if n>1 else '')
            w,h=float(p.mediabox.width),float(p.mediabox.height)
            p.merge_page(header(w,h,n,head))
            p.compress_content_streams()
            if n>=3:
                nav=out.add_annotation(n-1,Link(rect=(w-137,h-35.8,w-89,h-21.4),target_page_index=1))
                nav["/Dest"][0]=out.pages[1].indirect_reference
        add_symbol_maps(out)
        target=base/(stem+'.pdf')
        out.write(target)
        test=PdfReader(target)
        assert len(test.pages)==len(src.pages)
        assert not test.attachments
        named=test.named_destinations
        assert set(dests)==set(named)
        for name,ref in named.items():
            assert test.get_destination_page_number(ref)==src.get_destination_page_number(dests[name])
        internal,external=0,0
        for i,page in enumerate(test.pages):
            assert len(page.annotations or [])==len(src.pages[i].annotations or [])+int(i>=2)
            for annot in page.annotations or []:
                a=annot.get_object()
                if '/Dest' in a:
                    assert test.get_page_number(a['/Dest'][0].get_object())==1
                    internal+=1
                elif a['/A']['/S']=='/GoTo':
                    assert a['/A']['/D'] in named
                    internal+=1
                else:
                    assert a['/A']['/S']=='/URI'
                    external+=1
        print(len(test.pages),'pages,',internal,'internal links,',external,'external links.')
        print('Wrote',target)
if __name__=='__main__':build()

