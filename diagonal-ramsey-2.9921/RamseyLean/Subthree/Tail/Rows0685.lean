import Subthree.PriceTail

/-! Certified tail tests on the half-open index interval [685,715). -/
namespace Subthree.Regular.Enclose
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000000

theorem tail_0685_0686 : Complete tail 685 686 :=
  of_batch [35523742437088172774116804817268495850481726849584] (by decide +kernel)

theorem tail_0686_0687 : Complete tail 686 687 :=
  of_batch [35475428937423503841684404845437824420484543782441] (by decide +kernel)

theorem tail_0687_0688 : Complete tail 687 688 :=
  of_batch [35426833552256287148412404873645654700487364565469] (by decide +kernel)

theorem tail_0688_0689 : Complete tail 688 689 :=
  of_batch [35377955894891596803875304901892317160490189231715] (by decide +kernel)

theorem tail_0689_0690 : Complete tail 689 690 :=
  of_batch [0] (by decide +kernel)

theorem tail_0690_0691 : Complete tail 690 691 :=
  of_batch [35279352200329509374327904958503473480495850347347] (by decide +kernel)

theorem tail_0691_0692 : Complete tail 691 692 :=
  of_batch [35229625373090380926582404986868641430498686864142] (by decide +kernel)

theorem tail_0692_0693 : Complete tail 692 693 :=
  of_batch [0] (by decide +kernel)

theorem tail_0693_0694 : Complete tail 693 694 :=
  of_batch [35129319758218927605213405043719862390504371986238] (by decide +kernel)

theorem tail_0694_0695 : Complete tail 694 695 :=
  of_batch [35078740160091966037208205072206605870507220660586] (by decide +kernel)

theorem tail_0695_0696 : Complete tail 695 696 :=
  of_batch [35027875488704620061297705100734569690510073456968] (by decide +kernel)

theorem tail_0696_0697 : Complete tail 696 697 :=
  of_batch [34976725330119324031026205129304106150512930410614] (by decide +kernel)

theorem tail_0697_0698 : Complete tail 697 698 :=
  of_batch [34925289266826750073872505157915570470515791557046] (by decide +kernel)

theorem tail_0698_0699 : Complete tail 698 699 :=
  of_batch [34873566877750913407998205186569320810518656932080] (by decide +kernel)

theorem tail_0699_0700 : Complete tail 699 700 :=
  of_batch [34821557738255861713217105215265718290521526571828] (by decide +kernel)

theorem tail_0700_0701 : Complete tail 700 701 :=
  of_batch [34769261420008119929086805244005127090524400512708] (by decide +kernel)

theorem tail_0701_0702 : Complete tail 701 702 :=
  of_batch [34716677491111898248960205272787914400527278791439] (by decide +kernel)

theorem tail_0702_0703 : Complete tail 702 703 :=
  of_batch [34663805515899883283132105301614450560530161445055] (by decide +kernel)

theorem tail_0703_0704 : Complete tail 703 704 :=
  of_batch [34610645055034232723759105330485109030533048510902] (by decide +kernel)

theorem tail_0704_0705 : Complete tail 704 705 :=
  of_batch [34557195665389291538670805359400266480535940026647] (by decide +kernel)

theorem tail_0705_0706 : Complete tail 705 706 :=
  of_batch [34503456900100487003749605388360302790538836030278] (by decide +kernel)

theorem tail_0706_0707 : Complete tail 706 707 :=
  of_batch [34449428308466684946691205417365601130541736560112] (by decide +kernel)

theorem tail_0707_0708 : Complete tail 707 708 :=
  of_batch [34395109435926881547010005446416548000544641654799] (by decide +kernel)

theorem tail_0708_0709 : Complete tail 708 709 :=
  of_batch [34340499824038062181721505475513533270547551353326] (by decide +kernel)

theorem tail_0709_0710 : Complete tail 709 710 :=
  of_batch [34285599010473153943018605504656950210550465695020] (by decide +kernel)

theorem tail_0710_0711 : Complete tail 710 711 :=
  of_batch [34230406528944899878420305533847195560553384719555] (by decide +kernel)

theorem tail_0711_0712 : Complete tail 711 712 :=
  of_batch [34174921909148823984941105563084669590556308466958] (by decide +kernel)

theorem tail_0712_0713 : Complete tail 712 713 :=
  of_batch [34119144676783087143652105592369776120559236977611] (by decide +kernel)

theorem tail_0713_0714 : Complete tail 713 714 :=
  of_batch [34063074353494029752342205621702922580562170292257] (by decide +kernel)

theorem tail_0714_0715 : Complete tail 714 715 :=
  of_batch [34006710456822403711297805651084520070565108452006] (by decide +kernel)

theorem tail_0685_0715 : Complete tail 685 715 :=
  (Complete.join (Complete.join (Complete.join (Complete.join tail_0685_0686 (Complete.join tail_0686_0687 tail_0687_0688)) (Complete.join (Complete.join tail_0688_0689 tail_0689_0690) (Complete.join tail_0690_0691 tail_0691_0692))) (Complete.join (Complete.join (Complete.join tail_0692_0693 tail_0693_0694) (Complete.join tail_0694_0695 tail_0695_0696)) (Complete.join (Complete.join tail_0696_0697 tail_0697_0698) (Complete.join tail_0698_0699 tail_0699_0700)))) (Complete.join (Complete.join (Complete.join tail_0700_0701 (Complete.join tail_0701_0702 tail_0702_0703)) (Complete.join (Complete.join tail_0703_0704 tail_0704_0705) (Complete.join tail_0705_0706 tail_0706_0707))) (Complete.join (Complete.join (Complete.join tail_0707_0708 tail_0708_0709) (Complete.join tail_0709_0710 tail_0710_0711)) (Complete.join (Complete.join tail_0711_0712 tail_0712_0713) (Complete.join tail_0713_0714 tail_0714_0715)))))

end Subthree.Regular.Enclose
