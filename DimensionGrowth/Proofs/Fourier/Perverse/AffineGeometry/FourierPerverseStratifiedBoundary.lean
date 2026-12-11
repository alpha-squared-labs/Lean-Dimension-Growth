/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseRamifiedModel
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.SmoothStratumOfClosed
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedDirectImageComposition

/-! Noetherian induction on the boundary in a smooth proper model. Its
components and their intersections may be singular. On a smooth stratum
the rank-one sheaf extends to the finite normalization of its closure. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
  Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
  hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
variable (k : Type) [Field k] [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime] (hi : IsUnit (ℓ : k))
  {X : Scheme.{0}} (p : X ⟶ Spec (.of k)) {A : Type} [CommRing A] [IsNoetherianRing A]
  (π : X ⟶ Spec (.of A)) [IsProper π]
local notation "Λ" => ZMod ℓ
local notation "D" f:arg => etaleModuleDirectImage.{0,0} (Λ) f
local notation "E" T:arg => unitSheaf (X := T) ℓ

omit [IsAlgClosed k] in
private theorem normalStratum_properDirect [LocallyOfFiniteType p] {T : Scheme.{0}}
    [IsIntegral T] [IsNormal T] [IsNoetherian T] (u : T ⟶ X) [IsSeparated u]
    [LocallyQuasiFinite u] [LocallyOfFiniteType u] [QuasiCompact u] :
    IsConstructibleEtaleModule (Λ) ((D (u ≫ π)).obj (E T)) := by
  have : QuasiSeparated u := IsSeparated.instQuasiSeparated u
  have : IsNormal u.normalization := isNormal_normalization u (finite_irreducibleComponents_of_isCompact _)
  have : IsFinite u.fromNormalization := isFinite_fromNormalization_of_locallyOfFiniteType_over_field k p (u ≫ p) u rfl
  let q := u.fromNormalization ≫ π
  have : IsProper q := inferInstanceAs (IsProper (u.fromNormalization ≫ π))
  have fac : u.toNormalization ≫ q = u ≫ π := by rw [← Category.assoc,Scheme.Hom.toNormalization_fromNormalization]
  let e := ((etaleModuleDirectImageComp.{0,0} (Λ) u.toNormalization q _ fac.symm).app (E T)).symm ≪≫
    (D q).mapIso (denseResidueUnitIso ℓ u.toNormalization)
  let Q := IsConstructibleEtaleModule (X := Spec (.of A)) (Λ)
  have : Q.IsSerreClass := constructibleSerre (Λ) _
  exact Q.prop_of_iso (((D q).rightDerivedZeroIsoSelf.app (E u.normalization)) ≪≫ e.symm)
    (properResidueUnit ℓ q 0)

include hi in
/-- A smooth integral proper model over an affine Noetherian base gives
constructibility of the ordinary first direct image for every nonempty
open, allowing arbitrary closed boundary and non-finite proper models. -/
theorem smoothProperModel_open_firstResidue [IsIntegral X] (n : ℕ) [SmoothOfRelativeDimension n p]
    (W : X.Opens) (ne : (W : Set X).Nonempty) :
    IsConstructibleEtaleModule (Λ) (((D (W.ι ≫ π)).rightDerived 1).obj (E W.toScheme)) := by
  classical
  have : Smooth p := SmoothOfRelativeDimension.smooth n p
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  have : IsNoetherian X := ⟨⟩
  have : IsNormal (Spec (.of k)) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  have : IsNormal X := isNormal_of_smooth p
  revert ne
  apply (wellFounded_gt (α := X.Opens)).induction W
  clear W
  intro W ih ne
  by_cases top : W = ⊤
  · subst W
    have : IsIso (⊤ : X.Opens).ι := X.topIso.isIso_hom
    exact properResidueUnit ℓ ((⊤ : X.Opens).ι ≫ π) 1
  let Z := (W : Set X)ᶜ
  have zc : IsClosed Z := W.isOpen.isClosed_compl
  have zn : Z.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty,Set.compl_empty_iff] at h
    exact top (TopologicalSpace.Opens.ext (h.trans TopologicalSpace.Opens.coe_top.symm))
  obtain ⟨Y,T,i,ic,d,sm,nt,it,range⟩ := exists_smoothOfRelativeDimension_closedImmersion_of_isClosed p Z zc zn
  have lt := topologicalKrullDim_lt_of_isClosed_of_interior_eq_empty zc (W.isOpen.dense ne).interior_compl
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field n p).le
    (i ≫ Y.ι).isEmbedding.isInducing (range.subset.trans Set.inter_subset_left)
  rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field d (i ≫ Y.ι ≫ p)] at lt
  have dn : d < n := mod_cast lt
  let V := W ⊔ Y
  let j := X.homOfLE (show W ≤ V from le_sup_left)
  let i' := i ≫ X.homOfLE (show Y ≤ V from le_sup_right)
  have fi : i' ≫ V.ι = i ≫ Y.ι := by simp [i']
  have fj : j ≫ V.ι = W.ι := Scheme.homOfLE_ι X _
  have ri : Set.range i'.base = V.ι.base ⁻¹' Z := by
    ext x
    constructor
    · rintro ⟨t,rfl⟩
      have mem : (i' ≫ V.ι) t ∈ Set.range (i ≫ Y.ι).base := fi ▸ Set.mem_range_self t
      exact (range ▸ mem).1
    · intro hx
      have hV : x.val ∈ (W : Set X) ∪ (Y : Set X) := x.property
      have mem : x.val ∈ Set.range (i ≫ Y.ι).base := range ▸ ⟨hx,hV.resolve_left hx⟩
      obtain ⟨t,ht⟩ := mem
      exact ⟨t,V.ι.isOpenEmbedding.injective (show (i' ≫ V.ι) t = x.val by rw [fi]; exact ht)⟩
  have ci : IsClosedImmersion i' := IsClosedImmersion.of_isPreimmersion _ (ri ▸ zc.preimage V.ι.continuous)
  have comp : Set.range j.base = (Set.range i'.base)ᶜ := by
    rw [ri]
    ext x
    change (∃ t : W.toScheme, j t = x) ↔ ¬ x.val ∉ (W : Set X)
    rw [not_not]
    have app (t : W.toScheme) : (j t).val = t.val :=
      congrArg (fun f : W.toScheme ⟶ X ↦ f t) fj
    exact ⟨fun ⟨t,h⟩ ↦ by subst x; rw [app]; exact t.property,
      fun h ↦ ⟨⟨x.val,h⟩,Subtype.ext (app _)⟩⟩
  have properInclusion : W < V := lt_of_le_of_ne le_sup_left (by
    intro eq
    let t := Classical.choice nt
    have mem := range ▸ Set.mem_range_self (f := (i ≫ Y.ι).base) t
    exact mem.1 (eq ▸ (show (i ≫ Y.ι) t ∈ V from Or.inr mem.2)))
  have : Nonempty W.toScheme := ne.to_subtype
  have nv := ne.mono properInclusion.le
  have : Nonempty V.toScheme := nv.to_subtype
  have : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
  have : IsNormal V.toScheme := isNormal_of_smooth V.ι
  have : CompactSpace V.toScheme := isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact (V : Set X))
  have : IsLocallyNoetherian V.toScheme := LocallyOfFiniteType.isLocallyNoetherian V.ι
  have : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace i'
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian i'
  have : IsNoetherian T := ⟨⟩
  have : Smooth (i ≫ Y.ι ≫ p) := SmoothOfRelativeDimension.smooth d _
  have : IsNormal T := isNormal_of_smooth (i ≫ Y.ι ≫ p)
  have : IsReduced T := isReduced_of_isNormal _
  have : IsIntegral T := isIntegral_of_irreducibleSpace_of_isReduced _
  have : SmoothOfRelativeDimension d (i' ≫ V.ι ≫ p) := by rw [← Category.assoc,fi,Category.assoc]; exact sm
  have : SmoothOfRelativeDimension (d+(n-d)) (V.ι ≫ p) := by
    rw [show d+(n-d)=n by omega,← zero_add n]
    infer_instance
  have fac : j ≫ V.ι ≫ π = W.ι ≫ π := by rw [← Category.assoc,fj]
  rw [← fac]
  apply smoothBoundary_openStep_firstDirectImage ℓ j (V.ι ≫ π) k hi (V.ι ≫ p) i' comp d (n-d)
    (by omega) (ih V properInclusion nv)
  intro _
  rw [← Category.assoc,fi]
  exact normalStratum_properDirect k ℓ p π (i ≫ Y.ι)

include hi in
/-- On any nonempty open of a smooth integral proper model, the first
ordinary direct image is constructible at every finite prime-power
precision. The open may be specified by an open immersion, as in a
factorization of a finite étale cover over a basic open. -/
theorem smoothProperModel_firstDirectImage_arbitraryBoundary [IsIntegral X] (n : ℕ)
    [SmoothOfRelativeDimension n p] {U : Scheme.{0}} [Nonempty U] (j : U ⟶ X) [IsOpenImmersion j]
    (a : ℕ) (M : ModuleCat.{1} (ZMod (ℓ^(a+1)))) (fg : Module.Finite (ZMod (ℓ^(a+1))) M) :
    IsConstructibleEtaleModule (ZMod (ℓ^(a+1)))
      (((etaleModuleDirectImage.{0,0} (ZMod (ℓ^(a+1))) (j ≫ π)).rightDerived 1).obj
        ((constantSheaf U.smallEtaleTopology (ModuleCat.{1} (ZMod (ℓ^(a+1))))).obj M)) := by
  apply rightDerived_constant_primePower_of_residue ℓ a (j ≫ π) 1 _ M fg
  let W := j.opensRange
  let u := j.isoOpensRange.hom
  have : IsIso u := j.isoOpensRange.isIso_hom
  have ne : (W : Set X).Nonempty := Set.range_nonempty _
  have : Nonempty W.toScheme := ne.to_subtype
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  have : Smooth p := SmoothOfRelativeDimension.smooth n p
  have : IsNormal (Spec (.of k)) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  have : IsNormal X := isNormal_of_smooth p
  have : IsNormal W.toScheme := isNormal_of_smooth W.ι
  let e := finitePrefix_rightDerivedDirectImageIso (Λ) u (W.ι ≫ π) (E U) 1 ≪≫
    ((D (W.ι ≫ π)).rightDerived 1).mapIso (denseResidueUnitIso ℓ u)
  let Q := IsConstructibleEtaleModule (X := Spec (.of A)) (Λ)
  have : Q.IsSerreClass := constructibleSerre (Λ) _
  have fac : u ≫ W.ι ≫ π = j ≫ π := by rw [← Category.assoc,j.isoOpensRange_hom_ι]
  rw [← fac]
  exact Q.prop_of_iso e.symm (smoothProperModel_open_firstResidue k ℓ hi p π n W ne)

end DimensionGrowth.Fourier
