/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.Polynomials.FactorSpecialization
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantFrameTests

/-! Fixed-degree relations among polynomial outputs are determined by finitely
many vanishing tests in the parameter ring. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.SingleLineCubicScroll
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def hasBoundedOutputRelation {k : Type} [Field k] {m n : ℕ} (Q : Fin n → Poly k m) (d : ℕ) : Prop :=
  ∃ P : Poly k n, P ≠ 0 ∧ P.totalDegree ≤ d ∧ aeval Q P = 0

theorem boundedOutputRelationTests {R : Type} [CommRing R] {n m : ℕ}
    (Q : Fin n → Poly R m) (d : ℕ) :
    ∃ H : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l), (∀ c ∈ H, φ c = 0 ↔ ψ c = 0) →
      (hasBoundedOutputRelation (fun i ↦ map φ (Q i)) d ↔
       hasBoundedOutputRelation (fun i ↦ map ψ (Q i)) d) := by
  classical
  let I := AffineTerms n d
  let o := Fintype.equivFin I
  let T := Poly R (Fintype.card I)
  let P : Poly T n := affineFromCoefficients (fun i : I ↦ X (o i))
  let B : Poly T m := aeval (fun i ↦ map (C : R →+* T) (Q i)) P
  let W : Finset T := (B.support.image B.coeff) ∪ (Finset.univ.image (fun i : I ↦ X (o i)))
  obtain ⟨H,frame⟩ := polynomialFrame_specialization W
  have calcB {K : Type} [Field K] (ρ : R →+* K) (z : Vec K (Fintype.card I)) :
      map (eval₂Hom ρ z) B =
        aeval (fun i ↦ map ρ (Q i)) (affineFromCoefficients (fun i : I ↦ z (o i))) := by
    rw [show B = _ from rfl,map_aeval_eq_aeval_map_map]
    have base : (eval₂Hom ρ z).comp (C : R →+* T) = ρ := by ext; simp
    have images : (fun i ↦ map (eval₂Hom ρ z) (map (C : R →+* T) (Q i))) =
        (fun i ↦ map ρ (Q i)) := by
      funext i
      rw [map_map,base]
    simp only [images,P,map_affineFromCoefficients,Function.comp_def,coe_eval₂Hom,eval₂_X]
    rfl
  have transport {k l : Type} [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l) (same : ∀ c ∈ H, φ c=0 ↔ ψ c=0)
      (rel : hasBoundedOutputRelation (fun i ↦ map φ (Q i)) d) :
      hasBoundedOutputRelation (fun i ↦ map ψ (Q i)) d := by
    obtain ⟨A,nz,bound,ann⟩ := rel
    let a : I → k := fun i ↦ A.coeff i.val
    let z : Vec k (Fintype.card I) := a ∘ o.symm
    have old : affineFromCoefficients (fun i : I ↦ z (o i)) = A := by
      simpa [z,a] using affineFromCoefficients_recover A bound
    have eq : map (eval₂Hom φ z) B = 0 := by rw [calcB,old,ann]
    obtain ⟨w,keep⟩ := frame k l φ ψ same z
    let A' : Poly l n := affineFromCoefficients (fun i : I ↦ w (o i))
    refine ⟨A',?_,degree_affineFromCoefficients _,?_⟩
    · intro zero
      apply nz
      rw [←old]
      have all (i : I) : z (o i) = 0 := by
        have eq' := congrArg (fun P : Poly l n ↦ P.coeff i.val) zero
        have hw : w (o i) = 0 := by simpa [A',coeff_affineFromCoefficients] using eq'
        have kx := keep (X (o i)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        simpa only [eval₂_X] using kx.mpr (by simpa using hw)
      simp [affineFromCoefficients,all]
    · rw [←calcB]
      ext b
      by_cases hb : b ∈ B.support
      · have hold : eval₂ φ z (B.coeff b) = 0 := by
          simpa only [coeff_map,coe_eval₂Hom,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,Pi.zero_apply] using
            congrArg (fun P : Poly k m ↦ P.coeff b) eq
        simpa only [coeff_map,coe_eval₂Hom,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,Pi.zero_apply] using (keep (B.coeff b) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb))).mp hold
      · have hb' : B.coeff b = 0 := notMem_support_iff.mp hb
        rw [coeff_map,hb',map_zero]
        rfl
  exact ⟨H,fun k l _ _ _ _ φ ψ same ↦ ⟨transport φ ψ same,transport ψ φ (fun c hc ↦ (same c hc).symm)⟩⟩

end DimensionGrowth.SingleLineCubicScroll
