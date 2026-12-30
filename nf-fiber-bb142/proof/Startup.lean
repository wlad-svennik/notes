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
namespace Boot
set_option maxRecDepth 30000
theorem entire : Cut 386820 ⟨0,0,0,0⟩ ⟨127,-10,126633165554229451143449246932340679262491379966069161438959446376724670620869132039177814234135655854743094106077312317126553191153224927771255813654148927041674064588607323860,9891⟩ :=
  (cat (cat (cat (cat prefix0 prefix19200) (cat prefix38400 (cat prefix57600 prefix76800))) (cat (cat prefix96000 prefix115200) (cat prefix134400 (cat prefix153600 prefix172800)))) (cat (cat (cat prefix192000 prefix211200) (cat prefix230400 (cat prefix249600 prefix268800))) (cat (cat prefix288000 (cat prefix307200 prefix326400)) (cat prefix345600 (cat prefix364800 prefix384000)))))
theorem startup : run 386820 ⟨0,0,0,0⟩ = ⟨127,-10,126633165554229451143449246932340679262491379966069161438959446376724670620869132039177814234135655854743094106077312317126553191153224927771255813654148927041674064588607323860,9891⟩ := entire.result
#print axioms startup
end Boot
