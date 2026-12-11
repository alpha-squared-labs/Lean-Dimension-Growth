/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantScalarProducts
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame

/-! Dimension of the frequency projection of level six. Split the
displacement at ranks one and at least two. At rank one the trace
section has dimension four, while at rank at least two the scalar
product conditions leave at most one matrix parameter. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

private theorem remainingSixGeometry :
    ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k] (U : Vec k 8 →ₗ[k] Mat k 3)
      (L : Mat k 3 →ₗ[k] Vec k 8) (N : Mat k 3), Function.Injective U → N≠0 →
      (∀ h, (N*U h).trace=0) → ∃ Y : Set (Vec k (8+8)), complexity Y b ∧ dimAtMost Y 9 ∧
      ∀ (h : Vec k 8) (A : Mat k 3), h≠0 →
        ((U h).rank=1 ∧ A.rank≤1) ∨ A∈determinantScalarProducts (U h) → Fin.append h (L A)∈Y := by
  obtain ⟨r,low⟩ := determinantFrame_rankLtComplexity (9+8) 2 1
  obtain ⟨v,zeros⟩ := determinantFrame_rankLtComplexity (9+8) 1 1
  obtain ⟨o,nonzero⟩ := constructibleComplement_bound (9+8) v
  obtain ⟨e,high⟩ := constructibleComplement_bound (9+8) r
  obtain ⟨s,scalar⟩ := determinantScalarProducts_complexity (9+8)
  let d := r+o+r*o
  let b₁ := d+(r+s)+d*(r+s)
  let b₂ := e+s+e*s
  obtain ⟨b,project⟩ := determinantFrame_linearImage (9+8) (8+8) (b₁+b₂)
  refine ⟨b,?_⟩
  intro k _ _ U L N inj nz orth
  let K := ternaryMatrixFrame k
  let first : Vec k (9+8) →ₗ[k] Vec k 9 := LinearMap.pi fun i ↦ LinearMap.proj (i.castAdd 8)
  let last : Vec k (9+8) →ₗ[k] Vec k 8 := LinearMap.pi fun i ↦ LinearMap.proj (i.natAdd 9)
  let A := K.toLinearMap.comp first
  let H := U.comp last
  let J := (splitEndpointCoordinates k 8 8).symm.toLinearMap.comp (last.prod (L.comp A))
  let P := {z : Vec k (9+8) | (H z).rank=1 ∧ ((A z).rank<2 ∨ A z∈determinantScalarProducts (H z))}
  let Q := {z : Vec k (9+8) | 2≤(H z).rank ∧ A z∈determinantScalarProducts (H z)}
  have rank (M : Vec k (9+8) →ₗ[k] Mat k 3) : complexity {z | (M z).rank<2} r := by
    simpa only [determinantLinearMatrix_eval] using low k _ (determinantLinearMatrix_degree M)
  have scalarBound := scalar k A H
  have positive : complexity ({z : Vec k (9+8) | (H z).rank<1} : Set _)ᶜ o := by
    apply nonzero
    simpa only [determinantLinearMatrix_eval] using zeros k _ (determinantLinearMatrix_degree H)
  have cP : complexity P b₁ := by
    have full := ((rank H).inter positive).inter (complexity_union_add (rank A) scalarBound)
    convert full using 1
    ext z
    change ((H z).rank=1 ∧ _) ↔ ((H z).rank<2 ∧ ¬(H z).rank<1) ∧ _
    exact and_congr_left (fun _ ↦ by omega)
  have cQ : complexity Q b₂ := by
    convert (high k _ (rank H)).inter scalarBound using 1
    ext z
    change (2≤(H z).rank ∧ _) ↔ (¬(H z).rank<2 ∧ _)
    exact and_congr_left (fun _ ↦ by omega)
  have af (a : Vec k 9) (h : Vec k 8) : A (Fin.append a h)=K a :=
    congrArg K (funext fun i ↦ Fin.append_left a h i)
  have hf (a : Vec k 9) (h : Vec k 8) : H (Fin.append a h)=U h :=
    congrArg U (funext fun i ↦ Fin.append_right a h i)
  have fibre (h : Vec k 8) {m : ℕ} (mrank : finrank k (determinantScalarProducts (U h))≤m) :
      dimAtMost {a : Vec k 9 | K a∈determinantScalarProducts (U h)} m := by
    let W := (determinantScalarProducts (U h)).comap K.toLinearMap
    have le : finrank k W≤finrank k (determinantScalarProducts (U h)) :=
      (Submodule.equivMapOfInjective K.toLinearMap K.injective W).finrank_eq.le.trans
        (Submodule.finrank_mono (Submodule.map_comap_le ..))
    exact Or.inr ⟨_,subspace_affineDim W,by exact_mod_cast le.trans mrank⟩
  have rankBase : dimAtMost {a : Vec k 9 | (K a).rank≤1} 5 :=
    dimAtMost_subset (T:=K.symm '' {M : Mat k 3 | M.rank≤1})
      (fun a ha ↦ ⟨K a,ha,K.symm_apply_apply a⟩) (determinantRankOne_image_dimension K.symm.toLinearMap)
  have dimP : dimAtMost P 9 := by
    apply incidence_dimension_over_tail (d:=4) (e:=5) P ⟨b₁,cP⟩ _ (determinantSection_rankOneDisplacements U inj N nz orth)
    · exact fun z hz ↦ hz.1.le
    · intro h
      by_cases r1 : (U h).rank=1
      · have cap : finrank k (determinantScalarProducts (U h))≤5 := by
          obtain ⟨sing,inv⟩ := determinantScalarProducts_finrank (U h)
          by_cases zero : (U h).det=0
          · rw [sing zero,r1]; decide
          · exact (inv zero).trans (by decide)
        apply dimAtMost_subset _ (dimAtMost_union rankBase (fibre h cap))
        intro a hz
        have pt := hz.2
        change (A (Fin.append a h)).rank<2 ∨ A (Fin.append a h)∈determinantScalarProducts (H (Fin.append a h)) at pt
        rw [af,hf] at pt
        exact pt.imp Nat.le_of_lt_succ id
      · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun a hz ↦ r1 ((hf a h) ▸ hz.1))
  have dimQ : dimAtMost Q 9 := by
    apply incidence_dimension_over_tail (d:=8) (e:=1) Q ⟨b₂,cQ⟩ Set.univ
      (dimAtMost_of_affineDim_le _ (affineDim_univ 8).le) (fun _ _ ↦ Set.mem_univ _)
    intro h
    by_cases rk : 2≤(U h).rank
    · have cap : finrank k (determinantScalarProducts (U h))≤1 := by
        obtain ⟨sing,inv⟩ := determinantScalarProducts_finrank (U h)
        by_cases zero : (U h).det=0
        · rw [sing zero]; exact Nat.pow_le_pow_left (by omega : 3-(U h).rank≤1) 2
        · exact inv zero
      apply dimAtMost_subset _ (fibre h cap)
      intro a hz
      have pt := hz.2
      change A (Fin.append a h)∈determinantScalarProducts (H (Fin.append a h)) at pt
      change K a∈determinantScalarProducts (U h)
      simpa only [af,hf] using pt
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun a hz ↦ rk ((hf a h) ▸ hz.1))
  have out := project k (P∪Q) J (complexity_union_add cP cQ)
  refine ⟨J '' (P∪Q),out.1,out.2 9 (dimAtMost_union dimP dimQ),?_⟩
  intro h B nh eligible
  let a := K.symm B
  have ab : A (Fin.append a h)=B := (af a h).trans (K.apply_symm_apply B)
  have hb := hf a h
  have on : Fin.append a h∈P∪Q := by
    rcases eligible with ⟨r1,low⟩|sp
    · exact Or.inl ⟨hb ▸ r1,Or.inl (ab ▸ (Nat.lt_succ_of_le low))⟩
    have positive : 1≤(U h).rank := by
      by_contra! low
      exact nh (inj (((determinantFrame_rankLtOne _).mp low).trans U.map_zero.symm))
    by_cases r1 : (U h).rank=1
    · exact Or.inl ⟨hb ▸ r1,Or.inr (ab ▸ hb ▸ sp)⟩
    · exact Or.inr ⟨hb ▸ (by omega : 2≤(U h).rank),ab ▸ hb ▸ sp⟩
  refine ⟨Fin.append a h,on,?_⟩
  change Fin.append ((Fin.append a h) ∘ Fin.natAdd 9) (L (A (Fin.append a h)))=_
  rw [ab,show (Fin.append a h) ∘ Fin.natAdd 9=h from funext (fun i ↦ Fin.append_right a h i)]

/-- Projection of the whole level-six incidence to the original
sixteen coordinates, including every finite line intersection. -/
theorem determinantCoset_finiteSixGeometry :
    ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k] (U : Vec k 8 →ₗ[k] Mat k 3)
      (L : Mat k 3 →ₗ[k] Vec k 8) (N : Mat k 3), Function.Injective U → 2≤N.rank →
      (∀ h, (N*U h).trace=0) → ∃ Y : Set (Vec k (8+8)), complexity Y b ∧ codimAtLeast Y 6 ∧
      ∀ (h : Vec k 8) (A : Mat k 3), h≠0 → detExceptional 6 (U h) A → Fin.append h (L A)∈Y := by
  obtain ⟨a,one⟩ := determinantCoset_rankOneProductSupport
  obtain ⟨b,rest⟩ := remainingSixGeometry
  refine ⟨a+b,?_⟩
  intro k _ _ U L N inj rank orth
  have nz : N≠0 := by rintro rfl; rw [rank_zero] at rank; omega
  obtain ⟨S,cS,dS,zero⟩ := one k U L N inj rank orth
  obtain ⟨T,cT,dT,other⟩ := rest k U L N inj nz orth
  have d₁ : dimAtMost S (10:ℕ) := dS.elim Or.inl (fun bd ↦ dimAtMost_of_affineDim_le _ bd.2)
  have d₂ : dimAtMost T (10:ℕ) := dimAtMost_of_affineDim_le _ ((affineDim_le_of_dimAtMost dT).trans
    (by exact_mod_cast (by decide : 9≤10)))
  refine ⟨S∪T,complexity_union_add cS cT,Or.inr ⟨by decide,affineDim_le_of_dimAtMost (dimAtMost_union d₁ d₂)⟩,?_⟩
  intro h A nh level
  rcases level with z|⟨one,rh|left|right⟩|⟨invert,scalar⟩|⟨_,left,right⟩
  · exact Or.inr (other h A nh (Or.inr (z ▸ Submodule.zero_mem _)))
  · exact Or.inr (other h A nh (Or.inl ⟨rh,one.le⟩))
  · exact Or.inl (zero h A one (Or.inl left))
  · exact Or.inl (zero h A one (Or.inr right))
  · exact Or.inr (other h A nh (Or.inr (determinantScalarProducts_of_invertible A (U h) invert scalar)))
  · apply Or.inr (other h A nh (Or.inr ?_))
    change A*U h∈k ∙ (1 : Mat k 3) ∧ U h*A∈k ∙ (1 : Mat k 3)
    rw [left,right]
    exact ⟨Submodule.zero_mem _,Submodule.zero_mem _⟩

end DimensionGrowth
