import Trail00
import Trail01
import Trail02
import Trail03
import Trail04
import Trail05
import Trail06
import Trail07
import Trail08
import Trail09
import Trail10
import Trail11
import Trail12
import Trail13
import Trail14
import Trail15
import Trail16
import Trail17
import Trail18
import Trail19
import Trail20
import Trail21
import Trail22
namespace Boot
set_option maxRecDepth 30000
theorem entire : Cut 431118 ⟨0,0,0,0⟩ ⟨127,-10,126633165554229451143449246932340679262491379966069161438959446376724670620869132039177814234135655854743094106077312317126553191153224927771255813654148927041674064588607323860,9891⟩ :=
  (cat (cat (cat (cat prefix0 prefix19200) (cat prefix38400 (cat prefix57600 prefix76800))) (cat (cat prefix96000 (cat prefix115200 prefix134400)) (cat prefix153600 (cat prefix172800 prefix192000)))) (cat (cat (cat prefix211200 (cat prefix230400 prefix249600)) (cat prefix268800 (cat prefix288000 prefix307200))) (cat (cat prefix326400 (cat prefix345600 prefix364800)) (cat prefix384000 (cat prefix403200 prefix422400)))))
theorem startup : run 431118 ⟨0,0,0,0⟩ = ⟨127,-10,126633165554229451143449246932340679262491379966069161438959446376724670620869132039177814234135655854743094106077312317126553191153224927771255813654148927041674064588607323860,9891⟩ := entire.result
#print axioms startup
end Boot
