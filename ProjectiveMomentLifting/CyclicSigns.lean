import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A kernel-checked sign estimate for twelve samples. -/
namespace ProjectiveMomentLifting.Cyclic

def both (f : ℤ → Bool) := f 1 && f (-1)

def verify (r a b c d e f g : ℤ) : Bool :=
  decide (100000 * (2000*r^2 + 1193*(a^2 + 3*b^2 + c^2 + 3*d^2) +
    880*(e^2 + 3*f^2)) + 2386*g ≤ 28800000000)

def checkModes (r a b c d e f : ℤ) : Bool :=
  let z := a*b+c*d
  verify r a b c d e f (173205*z) && verify r a b c d e f (173206*z)

def pattern (a b c d e f g h i j k l : ℤ) : Bool :=
  checkModes (a+b+c+d+e+f+g+h+i+j+k+l)
    (2*(a-g)+(c-i)-(e-k)) ((b-h)-(f-l))
    (2*(d-j)+(b-h)+(f-l)) ((c-i)+(e-k))
    (2*(a+g)+(b+h)-(c+i)-2*(d+j)-(e+k)+(f+l))
    ((b+h)+(c+i)-(e+k)-(f+l))

set_option maxHeartbeats 8000000 in
theorem signTable : (both fun a => both fun b => both fun c => both fun d => both fun e => both fun f => both fun g => both fun h => both fun i => both fun j => both fun k => both fun l =>
    pattern a b c d e f g h i j k l) = true := by decide +kernel

end ProjectiveMomentLifting.Cyclic
