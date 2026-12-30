import Std
namespace Internal
/-- The interface used by the interpretation. Compared with the 145-state
proof, the gate code `cell` and the tuple `pair` are separate. -/
class World (P : Type) where
  p : P
  q : P
  sep : p ≠ q
  pair : P → P → P
  l : P → P
  r : P → P
  left : ∀ x y, l (pair x y) = x
  right : ∀ x y, r (pair x y) = y
  cell : P → P → P
  rd : P → P → P
  diag : ∀ x t, rd (cell x t) x = t
  diff : ∀ x y, x ≠ y → rd (cell x p) y = rd (cell x q) y
  idem : rd (cell p (rd (cell p p) q)) q = rd (cell p p) q
  Map : (P → P) → Prop
  input : Map (fun x => x)
  const : ∀ a, Map (fun _ => a)
  comp : ∀ {f g}, Map f → Map g → Map (fun x => f (g x))
  projL : Map l
  projR : Map r
  join : ∀ {f g}, Map f → Map g → Map (fun x => pair (f x) (g x))
  code : ∀ {f g}, Map f → Map g → Map (fun x => cell (f x) (g x))
  read : ∀ {f g}, Map f → Map g → Map (fun x => rd (f x) (g x))
  collapse : ∀ {f}, Map f → rd (cell p (f p)) q = rd (cell p (f q)) q
  inverse : ∀ {f}, Map f → ∃ g, Map g ∧ ∀ t, f (g (f t)) = f t
end Internal
