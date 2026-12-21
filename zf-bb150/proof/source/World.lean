import PointModel
namespace Internal
class World (P : Type) where
  p : P
  q : P
  sep : p ≠ q
  pair : P → P → P
  l : P → P
  r : P → P
  left : ∀ x y, l (pair x y) = x
  right : ∀ x y, r (pair x y) = y
  rd : P → P → P
  diag : ∀ x t, rd (pair x t) x = t
  diff : ∀ x y, x ≠ y → rd (pair x p) y = rd (pair x q) y
  idem : rd (pair p (rd (pair p p) q)) q = rd (pair p p) q
  Map : (P → P) → Prop
  input : Map (fun x => x)
  const : ∀ a, Map (fun _ => a)
  comp : ∀ {f g}, Map f → Map g → Map (fun x => f (g x))
  projL : Map l
  projR : Map r
  join : ∀ {f g}, Map f → Map g → Map (fun x => pair (f x) (g x))
  read : ∀ {f g}, Map f → Map g → Map (fun x => rd (f x) (g x))
  collapse : ∀ {f}, Map f → rd (pair p (f p)) q = rd (pair p (f q)) q
  inverse : ∀ {f}, Map f → ∃ g, Map g ∧ ∀ t, f (g (f t)) = f t
  store : ∀ {f}, Map f → ∃ d e, ∀ {g}, Map g → ∃ z,
    ∀ y, rd d (pair (rd e z) y) = rd (f (rd d y)) (g (rd d y))
end Internal
