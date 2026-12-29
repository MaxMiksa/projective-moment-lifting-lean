import ProjectiveMomentLifting.AngularReduction
import ProjectiveMomentLifting.AngularCoding

noncomputable section
open Real MeasureTheory Set
namespace ProjectiveMomentLifting.JointBound.Sector
open RealIntegral Angular
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096



def accumulateC (a : Ct) : P → List Ct → List Ct
  | [], l => l
  | z::p, [] => scaleC z a :: accumulateC a p []
  | z::p, b::l => sumC (scaleC z a) b :: accumulateC a p l

def transformC : List Ct → Grid → List Ct → List Ct
  | a::l,p::k,u => accumulateC a p (transformC l k u)
  | _,_,u => u

def contractC : P → List Ct → Ct
  | z::w,a::l => sumC (scaleC z a) (contractC w l)
  | _,_ => embed zero

def matrixC : ℕ → P → List Ct → List Ct
  | n+1,z::w,l => contractC (z::w) l :: matrixC n w l
  | _,_,_ => []

def productsC : List Ct → List Ct → Ct
  | a::l,b::k => sumC (mulC a b) (productsC l k)
  | _,_ => embed zero

def seqC : ℕ → ℕ → List Ct
  | _,0 => []
  | i,n+1 => altC i :: seqC (i+1) n

abbrev Related := List.Forall₂ rel

theorem seq_ok (i n : ℕ) : Related (seq i n) (seqC i n) := by
  induction n generalizing i with
  | zero => exact .nil
  | succ n ih => exact .cons (ralt i) (ih _)

theorem accumulate_ok {a : T} {u : Ct} (h : rel a u) (p : P)
    {l : List T} {k : List Ct} (e : Related l k) :
    Related (accumulate a p l) (accumulateC u p k) := by
  induction p generalizing l k with
  | nil => simpa [accumulate,accumulateC]
  | cons z p ih =>
    cases e with
    | nil => exact .cons (rscale z h) (ih .nil)
    | cons g f => exact .cons (radd (rscale z h) g) (ih f)

theorem transform_ok {l : List T} {k : List Ct} (e : Related l k) (p : Grid) :
    Related (transform l p []) (transformC k p []) := by
  induction e generalizing p with
  | nil => cases p <;> exact .nil
  | cons g f ih =>
    cases p with
    | nil => exact .nil
    | cons a p => exact accumulate_ok g a (ih p)

theorem contract_ok {l : List T} {k : List Ct} (e : Related l k) (w : P) :
    rel (contract w l) (contractC w k) := by
  induction e generalizing w with
  | nil => cases w <;> exact embed_ok zero
  | cons g f ih =>
    cases w with
    | nil => exact embed_ok zero
    | cons z w => exact radd (rscale z g) (ih w)

theorem matrix_ok {l : List T} {k : List Ct} (e : Related l k) (n : ℕ) (w : P) :
    Related (matrix n w l) (matrixC n w k) := by
  induction n generalizing w with
  | zero => cases w <;> exact .nil
  | succ n ih =>
    cases w with
    | nil => exact .nil
    | cons z w => exact .cons (contract_ok e _) (ih w)

theorem products_ok {l a : List T} {k b : List Ct} (e : Related l k) (f : Related a b) :
    rel (products l a) (productsC k b) := by
  induction e generalizing a b with
  | nil => cases f <;> exact embed_ok zero
  | cons g t ih =>
    cases f with
    | nil => exact embed_ok zero
    | cons h s => exact radd (rmul g h) (ih s)

def encodedGrid := transformC (seqC 0 65) (weight 64 radials) []
def encodedGram := productsC encodedGrid (matrixC 65 moments encodedGrid)

theorem encoded_ok : rel sectorGram encodedGram := by
  have h := transform_ok (seq_ok 0 65) (weight 64 radials)
  exact products_ok h (matrix_ok h 65 moments)

end ProjectiveMomentLifting.JointBound.Sector
