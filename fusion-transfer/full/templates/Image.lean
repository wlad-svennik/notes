import Graph
namespace Wall
def page (i : Nat) : Nat :=
  @@PAGES@@

def read (pc : Nat) : Node :=
  let x := (page (pc/32)) >>> (92*(pc%32))
  ⟨decide (x%2=1),⟨(x >>> 1)%8,Nat.mod_lt _ (by decide)⟩,
   (x >>> 4)%256,(x >>> 12)%72057594037927936,(x >>> 68)%4096,(x >>> 80)%4096⟩
def program : Graph := ⟨read,@@COUNT@@⟩
def entry : Nat := @@ENTRY@@
def bootMask : Nat := 171
def chunk (g : Graph) (start : Nat) : Nat → Bool
 | 0 => true
 | n+1 => row g (start+n) && chunk g start n
end Wall
