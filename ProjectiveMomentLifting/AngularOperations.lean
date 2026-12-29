import ProjectiveMomentLifting.AngularGrid
import ProjectiveMomentLifting.GramPowers

noncomputable section
open Real MeasureTheory Set
namespace ProjectiveMomentLifting.JointBound.Sector
open RealIntegral Angular
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def zero : T := (([],[]),([],[]))

def accumulate (a : T) : P → List T → List T
  | [], l => l
  | z::p, [] => sm z a :: accumulate a p []
  | z::p, b::l => add (sm z a) b :: accumulate a p l

def transform : List T → Grid → List T → List T
  | a::l,p::k,u => accumulate a p (transform l k u)
  | _,_,u => u

def weight : ℕ → Grid → Grid
  | _,[] => []
  | n,p::l => scale (4^n) p :: weight (n-1) l

def contract : P → List T → T
  | z::w,a::l => add (sm z a) (contract w l)
  | _,_ => zero

def matrix : ℕ → P → List T → List T
  | n+1,z::w,l => contract (z::w) l :: matrix n w l
  | _,_,_ => []

def products : List T → List T → T
  | a::l,b::k => add (mul a b) (products l k)
  | _,_ => zero

end ProjectiveMomentLifting.JointBound.Sector
