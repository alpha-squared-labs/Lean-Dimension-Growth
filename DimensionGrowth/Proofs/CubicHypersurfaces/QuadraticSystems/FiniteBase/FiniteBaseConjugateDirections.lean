/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointConjugateNormalRank
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointInjection
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import TauCeti.RingTheory.MvPolynomial.Finrank
import Mathlib.Algebra.MvPolynomial.Funext

/-! Two independent projected conjugate directions force at most four
independent quaternary quadrics on a finite projective base. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

variable {K : Type} [Field K] {f : ℕ}

private theorem binaryRootSpan (M : NormalForms K 4 f) {p q : Vec K 4}
    (hp : M.mapValue p = 0) (hq : M.mapValue q = 0) (hpq : M.mapValue (p+q) = 0) :
    ((K ∙ p ⊔ K ∙ q : Submodule K (Vec K 4)) : Set _) ⊆ M.fiber 0 := by
  intro z hz
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hv
  apply _root_.funext
  intro i
  have val {x} (h : M.mapValue x = 0) : eval x (M.outputs i) = 0 := congrFun h i
  change eval (a • p+b • q) (M.outputs i) = 0
  by_cases zero : a = 0
  · rw [zero,zero_smul,zero_add,(M.quadratic i).eval_smul,val hq,mul_zero]
  let s := b/a
  have as : a*s = b := by dsimp [s]; field_simp
  rw [show a • p+b • q = a • (p+s • q) by rw [smul_add,smul_smul,as],(M.quadratic i).eval_smul,
    quadratic_endpoint_interpolation (M.quadratic i),val hp,val hq,val hpq]
  ring

private theorem binarySpanRank {p q : Vec K 4} (hp : p ≠ 0) (hq : q ∉ K ∙ p) :
    finrank K (K ∙ p ⊔ K ∙ q : Submodule K (Vec K 4)) = 2 := by
  have nz : q ≠ 0 := fun h ↦ hq (by rw [h]; exact Submodule.zero_mem _)
  have dis : Disjoint (K ∙ p) (K ∙ q) := Submodule.disjoint_span_singleton_of_notMem hq
  have d := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ p) (K ∙ q)
  rwa [dis.eq_bot,finrank_bot,add_zero,finrank_span_singleton hp,finrank_span_singleton nz] at d

/-- If the variation modulo a fixed output line vanishes along a
two-dimensional normal subspace, restriction to its complement tests
every output combination using one scalar and a binary quadratic. -/
theorem quaternaryOutputs_binaryRestriction [Infinite K] (M : NormalForms K 4 f)
    (Z : Submodule K (Vec K 4)) (two : finrank K Z = 2) (w : Vec K f)
    (variation : ∀ z ∈ Z, ∀ x, M.mapValue (x+z)-M.mapValue x ∈ K ∙ w) : f ≤ 4 := by
  classical
  obtain ⟨Y,compl⟩ := Z.exists_isCompl
  let split := Z.prodEquivOfIsCompl Y compl
  have rankY : finrank K Y = 2 := by
    have d := split.finrank_eq
    rw [Module.finrank_prod,two,finrank_fin_fun] at d
    omega
  let coordinates := (Module.finBasisOfFinrankEq K Y rankY).equivFun
  let L := Y.subtype.comp coordinates.symm.toLinearMap
  let W := homogeneousSubmodule (Fin 2) K 2
  let test (i : Fin f) : W := ⟨linearPullback L (M.outputs i),homogeneous_linearPullback L (M.quadratic i)⟩
  let restrict := Fintype.linearCombination K test
  let A := (dotProductEquiv K (Fin f) w).prod restrict
  have inj : Function.Injective A := (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro a ha
    have annihilates : dot w a = 0 := congrArg Prod.fst ha
    have restriction : restrict a = 0 := congrArg Prod.snd ha
    have evalSum (x : Vec K 4) : eval x (∑ i, a i • M.outputs i) = dot a (M.mapValue x) := by
      simp [dot,NormalForms.mapValue,Algebra.smul_def]
    have zeroOn (y : Y) : dot a (M.mapValue y.val) = 0 := by
      let u := coordinates y
      have ev := congrArg (fun z : W ↦ eval u z.val) restriction
      have ident : L u = y.val := by
        change (coordinates.symm (coordinates y)).val = y.val
        rw [coordinates.symm_apply_apply]
      simpa [restrict,Fintype.linearCombination_apply,test,Algebra.smul_def,eval_linearPullback,ident,
        dot,NormalForms.mapValue] using ev
    have poly : ∑ i, a i • M.outputs i = 0 := by
      apply MvPolynomial.funext
      intro x
      let z := (split.symm x).1
      let y := (split.symm x).2
      have restore : y.val+z.val = x := by
        rw [add_comm]
        exact split.apply_symm_apply x
      obtain ⟨c,eq⟩ := Submodule.mem_span_singleton.mp (variation z z.property y)
      rw [restore] at eq
      have relation := congrArg (dot a) eq
      change a ⬝ᵥ (c • w) = a ⬝ᵥ (M.mapValue x-M.mapValue y) at relation
      rw [dotProduct_smul,smul_eq_mul,dotProduct_comm a w,show w ⬝ᵥ a = 0 from annihilates,
        mul_zero,dotProduct_sub,show a ⬝ᵥ M.mapValue y = 0 from zeroOn y,sub_zero] at relation
      rw [evalSum,map_zero]
      exact relation.symm
    exact _root_.funext (Fintype.linearIndependent_iff.mp M.independent a poly))))
  have d := LinearMap.finrank_le_finrank_of_injective (f := A) inj
  have rankW : finrank K W = 3 := by
    rw [show W = homogeneousSubmodule (Fin 2) K 2 from rfl,TauCeti.finrank_homogeneousSubmodule_eq_multichoose,
      Fintype.card_fin,Nat.multichoose_eq]
    decide
  simpa only [finrank_fin_fun,Module.finrank_prod,finrank_self,rankW] using d

/-- Two independent normal shifts with at most one output dimension
each force a common output line. A vanishing mixed value would put the
whole normal plane in the finite projective base. -/
theorem quaternaryFiniteBase_twoDirectionBound [IsAlgClosed K] (M : NormalForms K 4 f) (finite : M.base.Finite)
    (P Q : Submodule K (Vec K 4))
    (p q : Vec K 4) (hp : p ∈ P) (hq : q ∈ Q) (np : p ≠ 0) (out : q ∉ K ∙ p)
    (rp : M.mapValue p = 0) (rq : M.mapValue q = 0)
    (S T : Submodule K (Vec K f)) (rkS : finrank K S ≤ 1) (rkT : finrank K T ≤ 1)
    (s : ∀ a ∈ P, ∀ x, M.mapValue (x+a)-M.mapValue x ∈ S)
    (t : ∀ a ∈ Q, ∀ x, M.mapValue (x+a)-M.mapValue x ∈ T) : f ≤ 4 := by
  let Z : Submodule K (Vec K 4) := K ∙ p ⊔ K ∙ q
  have rank := binarySpanRank np out
  let w := M.mapValue (p+q)
  have mixed : w ≠ 0 := by
    intro zero
    have d := (affineDim_mono (binaryRootSpan M rp rq zero)).trans
      (affineDim_le_of_dimAtMost (normalForms_finiteBase_fibers M finite 0))
    rw [subspace_affineDim,rank] at d
    norm_num at d
  have inS : w ∈ S := by simpa [w,rq,add_comm q p] using s p hp q
  have inT : w ∈ T := by simpa [w,rp] using t q hq p
  have line (A : Submodule K (Vec K f)) (mem : w ∈ A) (small : finrank K A ≤ 1) : K ∙ w = A :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr mem)
      (by rw [finrank_span_singleton mixed]; exact small)
  apply quaternaryOutputs_binaryRestriction M Z rank w
  intro z hz x
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hz
  have umem := (Submodule.span_singleton_le_iff_mem p P).mpr hp hu
  have vmem := (Submodule.span_singleton_le_iff_mem q Q).mpr hq hv
  have one : M.mapValue (x+u)-M.mapValue x ∈ K ∙ w := (line S inS rkS) ▸ s u umem x
  have two : M.mapValue (x+u+v)-M.mapValue (x+u) ∈ K ∙ w := (line T inT rkT) ▸ t v vmem (x+u)
  simpa only [sub_add_sub_cancel,add_assoc] using (K ∙ w).add_mem two one

/-- Five independent outputs and a finite fundamental base force every
conjugate free plane into the span of two members of the orbit. -/
theorem endpointFiniteBase_twoConjugates {k : Type} [Field k] {n : ℕ}
    (E : Endpoint k n f 4) (two : (2 : Alg k) ≠ 0) (large : 5 ≤ f)
    (indep : LinearIndependent (Alg k) E.H) (finite : (endpointNormalForms E indep).base.Finite) :
    ∃ σ : Alg k ≃ₐ[k] Alg k, ∀ τ : Alg k ≃ₐ[k] Alg k, geometricPlaneAction n τ (geometricEndpointFreePlane E) ≤
      geometricEndpointFreePlane E ⊔ geometricPlaneAction n σ (geometricEndpointFreePlane E) := by
  classical
  let V (σ : Alg k ≃ₐ[k] Alg k) := geometricPlaneAction n σ (geometricEndpointFreePlane E)
  let M := endpointNormalForms E indep
  let N := endpointNormalProjection E
  by_cases nontrivial : ∃ σ, ∃ z ∈ V σ, N z ≠ 0
  · obtain ⟨σ,z,hz,nz⟩ := nontrivial
    apply endpointConjugates_of_commonNormalLine E (N z)
    intro τ y hy
    by_contra out
    obtain ⟨S,rkS,dS⟩ := endpointConjugate_outputRank E two indep finite σ
    obtain ⟨T,rkT,dT⟩ := endpointConjugate_outputRank E two indep finite τ
    have root (s) (u) (hu : u ∈ V s) : M.mapValue (N u) = 0 :=
      _root_.funext (endpointConjugate_normalZero E two s u hu)
    have h := quaternaryFiniteBase_twoDirectionBound M finite ((V σ).map N) ((V τ).map N)
      (N z) (N y) ⟨z,hz,rfl⟩ ⟨y,hy,rfl⟩ nz out (root σ z hz) (root τ y hy) S T rkS rkT dS dT
    omega
  · apply endpointConjugates_of_commonNormalLine E 0
    intro τ z hz
    have zero : N z = 0 := by_contra fun nonzero ↦ nontrivial ⟨τ,z,hz,nonzero⟩
    change N z ∈ (Alg k) ∙ (0:Vec (Alg k) 4)
    rw [zero]
    exact Submodule.zero_mem _

/-- The finite-projective-base diagonal of the count for four normal variables with finite
projective base for every f ≥ 5. The free plane, all normal coordinates and every projective base
point may be defined over an extension of the residue field. -/
theorem fourNormalSingle_of_finiteBase_five (f b : ℕ) (large : 5 ≤ f) :
    ∃ (C : ℝ) (b' : ℕ), ∀ (k : Type) [Field k] [Fintype k] (E : Endpoint k (f+4) f 4)
      (ψ : AddChar k ℂ) (indep : LinearIndependent (Alg k) E.H),
      ψ ≠ 1 → ringChar k ≠ 2 → complexity E.openSet b → (endpointNormalForms E indep).base.Finite →
      ∃ S : Set (Vec (Alg k) (f+4)), complexity S b' ∧ codimAtLeast S (f-4) ∧
        ∀ l, ‖E.original ψ 0 l false‖ ≤ C*residueSize k^(f+1) ∧
          (¬ geomGrid S l → E.original ψ 0 l false = 0) := by
  obtain ⟨C,B,bound⟩ := fourNormalSingle_of_twoGeneratingConjugates f b
  refine ⟨C,B,?_⟩
  intro k _ _ E ψ indep nontriv odd mask finite
  have two : (2:Alg k) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)
  exact bound k E ψ nontriv odd mask (singleEndpointIncidence_finiteBase E indep finite mask)
    (endpointFiniteBase_twoConjugates E two large indep finite)

end DimensionGrowth
