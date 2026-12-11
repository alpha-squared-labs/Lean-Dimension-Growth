/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicLargePair
import Mathlib.Algebra.MvPolynomial.Eval

/-! Polynomial equations for an axial flat phase. Multiplying the
barycentric frequency by the sum of the scalars clears its denominator.
The equations are defined over the residue field and commute with
every coefficient extension. -/
@[expose] public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

structure QuadricConicFlatData (k : Type) [Field k] where
  slope : Matrix (Fin 3) (Fin 9) k
  gradient : Fin 9 → Poly k 9
  outputs : Fin 6 → Poly k 3
  projection : Mat k 6
  tangent : Mat k 6
  mixedLift : Matrix (Fin 6) (Fin 3) k
  axisLift : Vec k 6
  axis : Vec k 3
  linear : Poly k 3
  quadratic : Vec k 3

namespace QuadricConicFlatData
variable {k : Type} [Field k] {R S : Type} [CommRing R] [CommRing S]

def tests (D : QuadricConicFlatData k) (ι : k →+* R) (s : Vec R 2) (h : Vec R 9) (a : R) (w : Vec R (6+3)) :
    Vec R (6+4) :=
  let σ := s 0+s 1
  let U := s 0*s 1
  let t := a • ((D.slope.map ι)*ᵥh)
  let f := σ • w+U • (fun i ↦ eval₂ ι h (D.gradient i))
  let T := front (n:=3) f+σ^2 • (fun i ↦ eval₂ ι t (D.outputs i))
  let W := D.mixedLift.map ι*ᵥt
  let Z := ι ∘ D.axisLift
  let e₂ := σ^2*(4*t 0*((ι ∘ D.quadratic) ⬝ᵥ t)-W ⬝ᵥ ((D.tangent.map ι)*ᵥW))-2*(Z ⬝ᵥ T)
  let e₁ := 4*t 0*(σ^2*eval₂ ι t D.linear+(back (m:=6) f) ⬝ᵥ (ι ∘ D.axis))-2*(W ⬝ᵥ T)
  Fin.append ((D.projection.map ι)*ᵥT-T) ![e₂,e₁,σ,t 0]

theorem tests_map (D : QuadricConicFlatData k) (ι : k →+* R) (φ : R →+* S)
    (s : Vec R 2) (h : Vec R 9) (a : R) (w : Vec R (6+3)) :
    φ ∘ D.tests ι s h a w=D.tests (φ.comp ι) (φ ∘ s) (φ ∘ h) (φ a) (φ ∘ w) := by
  let matrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) k) (x : Vec R n) : φ ∘ (A.map ι*ᵥx)=A.map (φ.comp ι)*ᵥ(φ ∘ x) := by
    funext i
    rw [Function.comp_apply,RingHom.map_mulVec]
    rfl
  have add {n : ℕ} (x y : Vec R n) : φ ∘ (x+y)=φ ∘ x+φ ∘ y := funext fun _ ↦ map_add ..
  have sub {n : ℕ} (x y : Vec R n) : φ ∘ (x-y)=φ ∘ x-φ ∘ y := funext fun _ ↦ map_sub ..
  have sm {n : ℕ} (r : R) (x : Vec R n) : φ ∘ (r • x)=(φ r) • (φ ∘ x) := funext fun _ ↦ map_mul ..
  have pol {m n : ℕ} (P : Fin n → Poly k m) (x : Vec R m) :
      φ ∘ (fun i ↦ eval₂ ι x (P i))=(fun i ↦ eval₂ (φ.comp ι) (φ ∘ x) (P i)) := by
    funext i;exact map_eval₂Hom _ _ _ _
  have head {m n : ℕ} (x : Vec R (m+n)) : φ ∘ (front (n:=n) x)=front (n:=n) (φ ∘ x) := rfl
  have tail {m n : ℕ} (x : Vec R (m+n)) : φ ∘ (back (m:=m) x)=back (m:=m) (φ ∘ x) := rfl
  have zc {n : ℕ} (x : Vec k n) : φ ∘ (ι ∘ x)=(φ.comp ι) ∘ x := rfl
  have first {m n : ℕ} (x : Vec R m) (y : Vec R n) : φ ∘ (Fin.append x y)=Fin.append (φ ∘ x) (φ ∘ y) := by
    funext i;cases i using Fin.addCases <;> simp [Function.comp_def,-Fin.natAdd_eq_addNat]
  unfold tests
  rw [first]
  apply congrArg₂ Fin.append
  · simp only [sub,matrix,add,sm,pol,head,map_add,map_mul,map_pow,Function.comp_apply]
  · have four (a b c d : R) : φ ∘ ![a,b,c,d]=![φ a,φ b,φ c,φ d] := by funext i;fin_cases i <;> rfl
    have mx {m n : ℕ} (A : Matrix (Fin m) (Fin n) k) (x : Vec R n) (i : Fin m) :
        φ ((A.map ι*ᵥx) i)=(A.map (φ.comp ι)*ᵥ(φ ∘ x)) i := congrFun (matrix A x) i
    have pol₁ {m : ℕ} (P : Poly k m) (x : Vec R m) : φ (eval₂ ι x P)=eval₂ (φ.comp ι) (φ ∘ x) P := map_eval₂Hom _ _ _ _
    rw [four]
    simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,RingHom.map_dotProduct,
      matrix,add,sm,pol,head,tail,zc,pol₁,Pi.smul_apply,smul_eq_mul,mx,Function.comp_apply]


def onTests {A : Type} [CommRing A] (x : Vec A (6+4)) : Prop :=
  (∀ i : Fin 6,x (i.castAdd 4)=0) ∧ x 6=0 ∧ x 7=0 ∧ x 8≠0 ∧ x 9≠0

def incidence (D : QuadricConicFlatData k) (ι : k →+* R) : Set (Vec R (2+((9+1)+(6+3)))) :=
  {x | let s := front (n:=19) x
       let b := back (m:=2) x
       let h := front (n:=1) (front (n:=9) b)
       let a := back (m:=9) (n:=1) (front (n:=9) b) 0
       onTests (D.tests ι s h a (back (m:=10) b))}

theorem incidence_pack (D : QuadricConicFlatData k) (ι : k →+* R) (s : Vec R 2) (h : Vec R 9) (a : Vec R 1) (w : Vec R (6+3)) :
    Fin.append s (Fin.append (Fin.append h a) w)∈D.incidence ι ↔ onTests (D.tests ι s h (a 0) w) := by
  have head {m n : ℕ} (x : Vec R m) (y : Vec R n) : front (Fin.append x y)=x := funext (Fin.append_left x y)
  have tail {m n : ℕ} (x : Vec R m) (y : Vec R n) : back (Fin.append x y)=y := funext (Fin.append_right x y)
  simp only [incidence,Set.mem_ofPred_eq,head,tail]

end QuadricConicFlatData
end DimensionGrowth
