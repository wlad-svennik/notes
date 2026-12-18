import RPRCore

namespace RPRCore
def readSample {V : Type u} (op : V → V → V) (H : V → V) (J s a : V) :=
 R op H s (op s (op (op (R op H s a) s) J))
end RPRCore
