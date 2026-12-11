/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryStrata
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTwistFamily
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryTernaryProjective
import Mathlib.LinearAlgebra.Matrix.Dual

/-! Polynomial expressions for the two binary frequency equations, the
binary coefficient, the residual phase and its eight original twists. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel
variable {k : Type} [Field k] (M : SixPolarBinaryModel k)

structure TwistValues (S : Type) where
  coefficient : S
  frequency : Vec S 2
  phase : S
  outputs : Vec S 8

private theorem equalValues {S : Type} {a b : TwistValues S} (h : a.coefficient=b.coefficient ∧
    a.frequency=b.frequency ∧ a.phase=b.phase ∧ a.outputs=b.outputs) : a=b := by
  cases a
  cases b
  simp_all

def TwistValues.map {R S : Type} (g : R → S) (v : TwistValues R) : TwistValues S :=
  ⟨g v.coefficient,g ∘ v.frequency,g v.phase,g ∘ v.outputs⟩

def twistValues {R : Type} [CommRing R] (ρ : k →+* R) (s : Vec R ((3+5)+(2+2))) (z : Vec R (3+2)) :
    TwistValues R :=
  let p : Vec R 3 := front (front s : Vec R (3+5))
  let h : Vec R 2 := front (back s : Vec R (2+2))
  let w : Vec R 2 := back (back s : Vec R (2+2))
  let x : Vec R 3 := front z
  let a : Vec R 2 := back z
  let f (y : Vec R 3) := ∑ i,ρ (M.factor (Pi.single i 1))*y i
  let D (y : Vec R 3) (i : Fin 2) := eval₂Hom ρ y (M.mixed i)
  let A (i : Fin 2) := ∑ j,ρ (M.matrix i j)*h j
  let q := ∑ i,h i*A i
  let G (y : Vec R 3) := eval₂Hom ρ y M.ternary.residual
  { coefficient := a 0*f x+a 1*f (x+p)
    frequency := fun i ↦ a 0*D x i+a 1*(D (x+p) i+2*f (x+p)*A i)+w i
    phase := a 0*G x+a 1*(f (x+p)*q+(∑ i,D (x+p) i*h i)+G (x+p))
    outputs := Fin.append (fun i ↦ a 1*eval₂Hom ρ (x+p) (M.ternary.outputs i)) x }

theorem twistValues_map {R S : Type} [CommRing R] [CommRing S] (ρ : k →+* R) (g : R →+* S)
    (s : Vec R ((3+5)+(2+2))) (z : Vec R (3+2)) :
    (M.twistValues ρ s z).map g=M.twistValues (g.comp ρ) (g ∘ s) (g ∘ z) := by
  apply equalValues
  refine ⟨?_,funext (fun i ↦ ?_),?_,funext (fun i ↦ ?_)⟩
  all_goals dsimp only [TwistValues.map,twistValues,Function.comp_apply]
  all_goals try cases i using Fin.addCases (m:=5) (n:=3)
  all_goals simp only [Fin.append_left,Fin.append_right,map_add,map_mul,map_sum,map_ofNat,MvPolynomial.map_eval₂Hom,
    RingHom.comp_apply,Pi.add_apply]
  all_goals rfl

def twistPolynomials : TwistValues (Poly k 17) :=
  M.twistValues C (front (m:=12) (n:=5) (X : Vec (Poly k 17) 17)) (back (m:=12) (n:=5) X)

theorem twistPolynomials_eval {E : Type} [Field E] (ρ : k →+* E) (s : Vec E 12) (z : Vec E 5) :
    M.twistPolynomials.map (eval₂Hom ρ (Fin.append s z))=M.twistValues ρ s z := by
  rw [twistPolynomials,M.twistValues_map]
  have coeff : (eval₂Hom ρ (Fin.append s z)).comp (C : k →+* Poly k 17)=ρ := RingHom.ext (fun i ↦ by simp)
  have readS : eval₂Hom ρ (Fin.append s z) ∘ (front (m:=12) (n:=5) (X : Vec (Poly k 17) 17))=s := by
    funext i
    simp [front]
  have readZ : eval₂Hom ρ (Fin.append s z) ∘ (back (m:=12) (n:=5) (X : Vec (Poly k 17) 17))=z := by
    funext i
    simp [back,-Fin.natAdd_eq_addNat]
  rw [coeff,readS,readZ]

theorem twistValues_ground (p : Vec k 3) (v : Vec k 5) (h w : Vec k 2) (z : Vec k (3+2)) :
    M.twistValues (RingHom.id k) (joinedBase p v h w) z=
    ⟨M.coefficient p z,M.binaryFrequency h w p z,M.constantPhase 0 h p 0 z,
      Fin.append (back z 1 • M.ternary.mapValue (front z+p)) (front z)⟩ := by
  have lin (x : Vec k 3) : (∑ i,M.factor (Pi.single i 1)*x i)=M.factor x := by
    have eq : ∑ i,x i • Pi.single i (1:k)=x := by ext j;simp [Pi.single_apply,mul_ite]
    conv_rhs => rw [←eq,map_sum]
    simp [mul_comm]
  have left {n m} (a : Vec k n) (b : Vec k m) : front (Fin.append a b)=a := funext (Fin.append_left a b)
  have right {n m} (a : Vec k n) (b : Vec k m) : back (Fin.append a b)=b := funext (Fin.append_right a b)
  apply equalValues
  refine ⟨?_,funext (fun i ↦ ?_),?_,?_⟩
  all_goals simp only [twistValues,joinedBase,left,right,RingHom.id_apply,lin,coefficient,binaryFrequency,constantPhase,
    tailValue,linearTerm,quad,dot,dotProduct,Matrix.mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    NormalForms.mapValue,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add,add_zero]
  all_goals rfl

def geometricBinaryModel : SixPolarBinaryModel (Alg k) where
  ternary := M.ternary.geometricModel
  factor := dotProductEquiv (Alg k) _ (fun i ↦ algebraMap k (Alg k) (M.factor (Pi.single i 1)))
  matrix := M.matrix.map (algebraMap k (Alg k))
  symmetric := M.symmetric.map _
  nonsingular := M.nonsingular.map (algebraMap k (Alg k)).mapMatrix
  mixed i := geometric (M.mixed i)
  homogeneous i := (M.homogeneous i).map _

theorem geometricBinary_factor_basis (i : Fin 3) :
    M.geometricBinaryModel.factor (Pi.single i 1)=algebraMap k (Alg k) (M.factor (Pi.single i 1)) := by
  change (fun j ↦ _) ⬝ᵥ Pi.single i 1=_
  simp

theorem geometricBinary_activity (active : M.factor≠0) : M.geometricBinaryModel.factor≠0 := by
  intro zero
  apply active
  apply LinearMap.ext (fun x ↦ ?_)
  have sum : ∑ i,x i • Pi.single i (1:k)=x := by ext;simp [Pi.single_apply,mul_ite]
  rw [←sum,map_sum]
  have eq (i : Fin 3) : M.factor (Pi.single i 1)=0 := (algebraMap k (Alg k)).injective (by
    rw [←M.geometricBinary_factor_basis,zero,LinearMap.zero_apply,map_zero])
  simp [eq]

theorem twistValues_geometric (s : Vec (Alg k) 12) (z : Vec (Alg k) 5) :
    M.geometricBinaryModel.twistValues (RingHom.id _) s z=M.twistValues (algebraMap k (Alg k)) s z := by
  apply equalValues
  refine ⟨?_,funext (fun i ↦ ?_),?_,funext (fun i ↦ ?_)⟩
  all_goals try cases i using Fin.addCases (m:=5) (n:=3)
  all_goals simp only [twistValues,Fin.append_left,Fin.append_right,RingHom.id_apply,M.geometricBinary_factor_basis]
  all_goals dsimp only [geometricBinaryModel,NormalForms.geometricModel,geometric,Matrix.map_apply]
  all_goals simp only [eval₂Hom_map_hom,RingHom.id_comp]

end DimensionGrowth.SixPolarBinaryModel
