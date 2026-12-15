from witness import SRC
p=SRC/"Joint/Cases196.lean"
s=p.read_text().replace("import Subthree.JointData","import Subthree.JointParts")
a="theorem price199 : checkJoints (spans block199) joints199 = true := by"
assert a+" decide +kernel" in s
parts=[]
for start in range(0,76,16):
    def cut(x):
        u=f'(({x}).drop {start})' if start else f'({x})'
        return f'({u}.take 16)' if start<64 else u
    parts.append(f'theorem slice{start} : checkJoints {cut("spans block199")} {cut("joints199")} = true := by decide +kernel')
parts.extend([a]+[f"  refine splitJoints _ _ 16 slice{i} ?_" for i in range(0,64,16)]+["  exact slice64"])
p.write_text(s.replace(a+" decide +kernel","\n".join(parts)))

