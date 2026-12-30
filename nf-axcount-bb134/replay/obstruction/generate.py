"""Emit a Lean invariant check for the seven rejected postfix rows."""
from pathlib import Path
import sys
sys.dont_write_bytecode = True
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"replay134"))
from projection import parse

def term(t):
    if type(t)==str:
        return "0" if t=="Z" else t.lower()
    if t[0]=="+":
        if t[1]=="Z": return "1"
        assert t[1][0]=="*"
        return "(E " + term(t[1][1]) + " " + term(t[1][2]) + ")"
    return "(I " + term(t[1]) + " " + term(t[2]) + ")"

def atom(t):
    assert t[0]=="*"
    return "Derives " + term(t[1]) + " " + term(t[2])

print("""import Std

/- R. Gutin. A necessary test for one rejected NF + CS program.
   The constructors are the fully detached Horn rules of Rejected.txt.
   We even allow the last row at a = 0. -/
namespace Obstruction

def pair (x y : Nat) := (x+y)*(x+y+1)/2 + y
def I (x y : Nat) := 2 * pair y x
def E (x y : Nat) := I x y + 1

inductive Derives : Nat → Nat → Prop
  | zero : Derives 0 0""")
for label,row in zip("GXLDKFS",Path(__file__).with_name("Rejected.txt").read_text().split(),strict=True):
    e=parse(row)
    chain=[]
    while e[0]=="+":
        chain.append(atom(e[1][1]))
        e=e[1][2]
    variables=" ".join(x.lower() for x in "ABC" if x in row)
    print(f"  | {label} ({variables} : Nat) : 0 < c → "+ " → ".join(chain+[atom(e)]))
print("""
def Safe (x y : Nat) : Prop :=
  (0 < x ∧ 0 < y) ∨ (x = 0 ∧ y % 2 = 0)

theorem pos {x y} (h : Safe x y) (p : 0 < x) : 0 < y := by
  unfold Safe at h
  omega

theorem left {x y} (p : 0 < x) : 0 < I x y := by
  unfold I pair
  omega

theorem right {x y} (p : 0 < y) : 0 < I x y := by
  have h : 1 * 2 ≤ (y+x)*(y+x+1) := Nat.mul_le_mul (by omega) (by omega)
  unfold I pair
  omega

theorem tag {x y} : 0 < E x y := Nat.succ_pos _

theorem safe {x y} (p : Derives x y) : Safe x y := by
  induction p with
  | zero => exact .inr ⟨rfl, rfl⟩
  | G a b c hc => exact .inl ⟨right hc, right (right hc)⟩
  | X a b c hc _ _ ha hb => exact .inl ⟨pos ha hc, pos hb hc⟩
  | L a b c hc => exact .inl ⟨left (left tag), right (right hc)⟩
  | D a b c hc _ _ =>
    by_cases pa : 0 < a
    · exact .inl ⟨pa, left (left tag)⟩
    · exact .inr ⟨by omega, by unfold I; omega⟩
  | K a c hc => exact .inl ⟨hc, right (right hc)⟩
  | F a b c hc _ ha => exact .inl ⟨left hc, left (pos ha hc)⟩
  | S b c hc => exact .inl ⟨right (left hc), left tag⟩

theorem excluded : ¬ Derives 0 1 := by
  intro h
  have k := safe h
  unfold Safe at k
  omega

#print axioms excluded
end Obstruction""")
