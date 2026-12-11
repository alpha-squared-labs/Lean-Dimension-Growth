/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoComponents
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagActivePolars
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! Descent of the normal hyperplane and its section vertex in the count in singular codimension two.
The image of the off-hyperplane singular locus has two normal parameters.
At transverse rank three an active radical cuts out one of them. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem codimTwoFlag_maximalComponents {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {n d R : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3) (essential : 8 ≤ effective F)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R)
    (rank : 3 ≤ R) (span : finrank k S+2=n) (ambient : d+3=n) (dim : affineDim (singularCone F)=d) :
    ∀ Z, maxSingularComponent F Z → Z ⊆ (H : Set _) := by
  have qr := S.finrank_quotient_add_finrank
  rw [finrank_fin_fun] at qr
  let b := finBasisOfFinrankEq k (Vec k n ⧸ S) (show finrank k (Vec k n ⧸ S)=2 by omega)
  let L := b.equivFun.toLinearMap.comp S.mkQ
  have ker : L.ker=S := by
    ext x
    change b.equivFun (S.mkQ x)=0 ↔ x∈S
    rw [b.equivFun.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero S
  let T := singularCone F \ (H : Set _)
  have fibre := normalFlag_singularOff_dimension hom flag L ker
  obtain ⟨y,_,_,_,hyper,_,_,rad⟩ := flag.2.2.2
  by_cases three : R=3
  · obtain ⟨P,_,nz,cover⟩ := normalFlag_projectedSingular_quadric hom flag (by omega) L ker
      (b.equivFun.surjective.comp S.mkQ_surjective)
    have image := (affineDim_mono ((Set.image_mono (Set.sdiff_subset : T ⊆ _)).trans cover)).trans
      (affineDim_le_of_dimAtMost (hypersurface_dimAtMost (d:=1) nz))
    have bound := fibre.trans (add_le_add_left image _)
    apply maximalSingularComponent_subset_of_offDimension hyper dim (by omega : 1+finrank k A<d)
    exact_mod_cast bound
  · have image := (affineDim_mono (Set.subset_univ (L '' T))).trans_eq (affineDim_univ 2)
    have bound := fibre.trans (add_le_add_left image _)
    apply maximalSingularComponent_subset_of_offDimension hyper dim (by omega : 2+finrank k A<d)
    exact_mod_cast bound

/-- For an arbitrary original characteristic-zero field, the only
remaining flag has a ground-field hyperplane and its full section
vertex. All top geometric singular components are in this hyperplane. -/
theorem codimTwo_descendedCases (hilbert : Claim.quadraticIdealOfSpan) {K : Type} [Field K] [CharZero K]
    {n : ℕ} {F : Poly K n} (geo : geoForm 3 F) (codim : singularCodim F 2) :
    effective F ≤ 7 ∨ withNormal F 3 (fun f _ ↦ 5≤f) ∨
      ∃ (H E : Submodule K (Vec K n)) (Z : Set (Vec (Alg K) n))
        (A : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ),
        invariantSection F H E ∧ (baseSpace E : Set _) = sectionVertex (geometric F) (baseSpace H) ∧
        (∀ W, maxSingularComponent (geometric F) W → W ⊆ (baseSpace H : Set _)) ∧
        maxSingularComponent (geometric F) Z ∧ finrank (Alg K) (Submodule.span (Alg K) Z)+2=n ∧
        3≤R ∧ normalFlag (geometric F) A (Submodule.span (Alg K) Z) (baseSpace H) R := by
  by_cases low : effective F≤7
  · exact Or.inl low
  rcases codimTwo_componentCases hilbert geo codim with small | linear | ⟨Z,A,H,R,component,span,rank,flag⟩
  · exact Or.inl small
  · exact Or.inr (Or.inl linear)
  have eq : effective (geometric F)=effective F := effective_baseChange F
  have essential : 8 ≤ effective (geometric F) := eq.symm ▸ (show 8 ≤ effective F by omega)
  obtain ⟨d,dim,ambient⟩ := codim
  have inside := codimTwoFlag_maximalComponents (F:=geometric F) (geo.1.map _) essential flag rank span (by omega) dim
  have hyper := flag.2.2.1
  obtain ⟨H₀,E₀,base,vertex,inv⟩ := quadricFlag_descends_of_containment F geo.1 component flag
    (by omega) rank inside
  exact Or.inr (Or.inr ⟨H₀,E₀,Z,A,R,inv,base ▸ vertex,base ▸ inside,component,span,rank,base ▸ flag⟩)

end DimensionGrowth
