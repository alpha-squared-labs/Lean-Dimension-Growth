/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightTangentKernel
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The fixed and moving tangential kernels in arbitrary tangent and normal
bases. The two coefficient vectors of a linear section are the kernel of
three linear equations over the original field. -/

@[expose] public noncomputable section
open Matrix Module
namespace DimensionGrowth.MovingEightPair
variable {k : Type} [Field k]

/-- Linear equations for the coefficients of a vector of linear forms
annihilated identically by the binary matrix pencil t₁A+t₂B. -/
def kernelEquations {m n : ℕ} (A B : Matrix (Fin m) (Fin n) k) :
    (Vec k n × Vec k n) →ₗ[k] ((Vec k m × Vec k m) × Vec k m) :=
  let l := LinearMap.fst k (Vec k n) (Vec k n)
  let r := LinearMap.snd k (Vec k n) (Vec k n)
  ((A.mulVecLin.comp l).prod (B.mulVecLin.comp r)).prod (A.mulVecLin.comp r+B.mulVecLin.comp l)

theorem mem_kernelEquations {m n : ℕ} (A B : Matrix (Fin m) (Fin n) k) (u v : Vec k n) :
    (u,v)∈(kernelEquations A B).ker ↔
      ∀ t : Vec k 2,(t 0 • A+t 1 • B) *ᵥ (t 0 • u+t 1 • v)=0 := by
  have form (t : Vec k 2) : (t 0 • A+t 1 • B) *ᵥ (t 0 • u+t 1 • v) =
      (t 0*t 0) • (A *ᵥ u)+(t 1*t 1) • (B *ᵥ v)+(t 0*t 1) • (A *ᵥ v+B *ᵥ u) := by
    simp only [add_mulVec,smul_mulVec,mulVec_add,mulVec_smul,smul_add,smul_smul,mul_comm (t 1) (t 0)]
    abel
  simp_rw [form]
  change ((A *ᵥ u,B *ᵥ v),A *ᵥ v+B *ᵥ u)=0 ↔ _
  constructor
  · intro eq t
    have a : A *ᵥ u=0 := congrArg (fun z ↦ z.1.1) eq
    have b : B *ᵥ v=0 := congrArg (fun z ↦ z.1.2) eq
    have c : A *ᵥ v+B *ᵥ u=0 := congrArg Prod.snd eq
    simp [a,b,c]
  · intro all
    have a : A *ᵥ u=0 := by simpa using all ![1,0]
    have b : B *ᵥ v=0 := by simpa using all ![0,1]
    have c : A *ᵥ v+B *ᵥ u=0 := by simpa [a,b] using all ![1,1]
    simp [a,b,c]

/-- Descend an actual moving section along any extension of fields. A
base-linear functional keeps a nonzero coordinate of the cross term while
commuting with all three coefficient equations. -/
theorem kernelSection_descends {E : Type} [Field E] [Algebra k E] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) k) (u v : Vec E n)
    (hit : (u,v)∈(kernelEquations (A.map (algebraMap k E)) (B.map (algebraMap k E))).ker)
    (moving : A.map (algebraMap k E) *ᵥ v≠0) :
    ∃ x y : Vec k n,(x,y)∈(kernelEquations A B).ker ∧ A *ᵥ y≠0 := by
  let ι := algebraMap k E
  obtain ⟨i,hi⟩ : ∃ i,(A.map ι *ᵥ v) i≠0 := by
    by_contra! zero
    exact moving (funext zero)
  obtain ⟨f,kept⟩ := Module.Projective.exists_dual_ne_zero k hi
  have comm (M : Matrix (Fin m) (Fin n) k) (z : Vec E n) (j) :
      f ((M.map ι *ᵥ z) j)=(M *ᵥ (f ∘ z)) j := by
    change f (∑ a,ι (M j a)*z a)=∑ a,M j a*f (z a)
    simp only [←Algebra.smul_def,map_sum,map_smul,smul_eq_mul,ι]
  change ((A.map ι *ᵥ u,B.map ι *ᵥ v),A.map ι *ᵥ v+B.map ι *ᵥ u)=0 at hit
  have hu : A.map ι *ᵥ u=0 := congrArg (fun z ↦ z.1.1) hit
  have hv : B.map ι *ᵥ v=0 := congrArg (fun z ↦ z.1.2) hit
  have mix : A.map ι *ᵥ v+B.map ι *ᵥ u=0 := congrArg Prod.snd hit
  refine ⟨f ∘ u,f ∘ v,?_,fun h ↦ kept ((comm A v i).trans (congrFun h i))⟩
  change ((A *ᵥ (f ∘ u),B *ᵥ (f ∘ v)),A *ᵥ (f ∘ v)+B *ᵥ (f ∘ u))=0
  apply Prod.ext
  · apply Prod.ext
    · exact funext fun j ↦ (comm A u j).symm.trans ((congrArg f (congrFun hu j)).trans f.map_zero)
    · exact funext fun j ↦ (comm B v j).symm.trans ((congrArg f (congrFun hv j)).trans f.map_zero)
  · funext j
    change (A *ᵥ (f ∘ v)) j+(B *ᵥ (f ∘ u)) j=0
    rw [←comm,←comm,←map_add]
    exact (congrArg f (congrFun mix j)).trans f.map_zero

variable [NeZero (2:k)]
variable {N V Z : Type} [AddCommGroup N] [Module k N] [AddCommGroup V] [Module k V] [AddCommGroup Z] [Module k Z]

/-- Normal, tangent and dual tangent coordinates may each be changed. The
common radical is the inverse image of the coefficient axis in that frame. -/
theorem commonKernel_in_frame (P : Pencil k 2) (reg : P.regular)
    (r : N ≃ₗ[k] Vec k 2) (e : V ≃ₗ[k] Vec k 6) (d : Z ≃ₗ[k] Vec k 6)
    (A : N → V → Z) (mat : ∀ t x,d (A t x)=tangentMatrix (r t) (P.matrix (r t)) *ᵥ e x) (x : V) :
    (∀ t,A t x=0) ↔ ∃ a : k,e x=![0,0,a,0,0,0] := by
  rw [←commonKernel_iff P reg]
  constructor
  · intro h t
    obtain ⟨s,rfl⟩ := r.surjective t
    rw [←mat,h,map_zero]
  · intro h t
    exact d.injective ((mat t x).trans ((h _).trans d.map_zero.symm))

/-- In arbitrary tangent and normal bases the degree-one kernel modulo the
common radical consists of one scalar parameter. -/
theorem linearKernel_in_frame (P : Pencil k 2) (reg : P.regular)
    (r : N ≃ₗ[k] Vec k 2) (e : V ≃ₗ[k] Vec k 6) (d : Z ≃ₗ[k] Vec k 6)
    (A : N → V → Z) (mat : ∀ t x,d (A t x)=tangentMatrix (r t) (P.matrix (r t)) *ᵥ e x) (v : N →ₗ[k] V) :
    (∀ t,A t (v t)=0) ↔ ∃ (c : k) (ℓ : N →ₗ[k] k), ∀ t,e (v t)=![-c*r t 1,c*r t 0,ℓ t,0,0,0] := by
  let L := e.toLinearMap.comp (v.comp r.symm.toLinearMap)
  constructor
  · intro h
    have ker (t) : tangentMatrix t (P.matrix t) *ᵥ L t=0 := by
      obtain ⟨s,rfl⟩ := r.surjective t
      rw [show L (r s)=e (v s) by simp [L],←mat,h,map_zero]
    obtain ⟨c,f,coords⟩ := (linearKernel_iff P reg L).mp ker
    exact ⟨c,f.comp r.toLinearMap,fun t ↦ by simpa [L] using coords (r t)⟩
  · rintro ⟨c,f,h⟩ t
    have ker := (linearKernel_iff P reg L).mpr ⟨c,f.comp r.symm.toLinearMap,fun u ↦ by
      simpa [L] using h (r.symm u)⟩ (r t)
    apply d.injective
    rw [mat,d.map_zero]
    simpa [L] using ker

end DimensionGrowth.MovingEightPair
