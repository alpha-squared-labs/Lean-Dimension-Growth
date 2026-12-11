/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.Stratification.FourierPerverseHigherProperModel
import all DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseStratifiedBoundary
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.SmoothStratumOfClosed

/-! Smooth stratification of an arbitrary closed boundary in a smooth integral
model, with the dimension and ordinary direct-image degree tracked at each step. -/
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

variable (k : Type) [Field k] {X : Scheme.{0}} (p : X ⟶ Spec (.of k))

section Stratification
variable [PerfectField k]

/-- A nonempty proper open can be enlarged strictly by adding one smooth integral
closed stratum of positive codimension in that larger open. The stratum is
locally closed in the original model. -/
theorem smoothOpen_exists_larger_of_arbitraryBoundary [IsIntegral X] [IsNoetherian X]
    (n : ℕ) [SmoothOfRelativeDimension n p] (W : X.Opens) (ne : (W : Set X).Nonempty) (top : W ≠ ⊤) :
    ∃ (V : X.Opens) (h : W < V) (T : Scheme.{0}) (_ : IsNoetherian T) (_ : IsIntegral T)
      (z : T ⟶ V.toScheme) (_ : IsClosedImmersion z) (d c : ℕ), 0 < c ∧ d+c=n ∧
      SmoothOfRelativeDimension d (z ≫ V.ι ≫ p) ∧
      Set.range (X.homOfLE h.le).base = (Set.range z.base)ᶜ := by
  classical
  have : Smooth p := SmoothOfRelativeDimension.smooth n _
  have : IsLocallyNoetherian X := IsNoetherian.toIsLocallyNoetherian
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
  have : CompactSpace V.toScheme := isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  have : IsLocallyNoetherian V.toScheme := LocallyOfFiniteType.isLocallyNoetherian V.ι
  have : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace i'
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian i'
  have : IsNoetherian T := ⟨⟩
  have : Smooth (i ≫ Y.ι ≫ p) := SmoothOfRelativeDimension.smooth d _
  have : IsReduced T := (i ≫ Y.ι ≫ p).isReduced_of_smooth
  have : IsIntegral T := isIntegral_of_irreducibleSpace_of_isReduced T
  have smooth : SmoothOfRelativeDimension d (i' ≫ V.ι ≫ p) := by rw [← Category.assoc,fi,Category.assoc]; exact sm
  exact ⟨V,properInclusion,T,inferInstance,inferInstance,i',ci,d,n-d,by omega,by omega,smooth,comp⟩

/-- Noetherian induction over nonempty opens. Each inductive step has one
smooth boundary stratum, strict increase of the open, and strict dimension
decrease d < n on that boundary. -/
theorem smoothOpen_induction_on_arbitraryBoundary [IsIntegral X] [IsNoetherian X]
    (n : ℕ) [SmoothOfRelativeDimension n p] (P : X.Opens → Prop) (whole : P ⊤)
    (step : ∀ (W V : X.Opens) (h : W < V), (W : Set X).Nonempty →
      ∀ (T : Scheme.{0}) [IsNoetherian T] [IsIntegral T] (z : T ⟶ V.toScheme) [IsClosedImmersion z]
        (d c : ℕ), 0 < c → d+c=n → SmoothOfRelativeDimension d (z ≫ V.ι ≫ p) →
        Set.range (X.homOfLE h.le).base = (Set.range z.base)ᶜ → P V → P W)
    (W : X.Opens) (ne : (W : Set X).Nonempty) : P W := by
  classical
  have : IsLocallyNoetherian X := IsNoetherian.toIsLocallyNoetherian
  revert ne
  apply (wellFounded_gt (α := X.Opens)).induction W
  clear W
  intro W ih ne
  by_cases top : W = ⊤
  · exact top ▸ whole
  obtain ⟨V,h,T,noeth,intT,z,closed,d,c,pos,dim,smooth,r⟩ :=
    smoothOpen_exists_larger_of_arbitraryBoundary k p n W ne top
  exact step W V h ne T z d c pos dim smooth r (ih V h (ne.mono h.le))

end Stratification

/-- The closed stratum added between two opens is contained in the complement
of every original open contained in the smaller one. -/
theorem addedBoundary_subset_originalComplement {O W V : X.Opens} (ow : O ≤ W) (wv : W ≤ V)
    {T : Scheme.{0}} (z : T ⟶ V.toScheme)
    (comp : Set.range (X.homOfLE wv).base = (Set.range z.base)ᶜ) :
    Set.range (z ≫ V.ι).base ⊆ (O : Set X)ᶜ := by
  rintro _ ⟨t,rfl⟩ mem
  let w : W.toScheme := ⟨V.ι (z t), ow mem⟩
  have appears : z t ∈ Set.range (X.homOfLE wv).base :=
    ⟨w,V.ι.isOpenEmbedding.injective (congrArg (fun f : W.toScheme ⟶ X ↦ f w) (Scheme.homOfLE_ι X wv))⟩
  exact (comp ▸ appears) (Set.mem_range_self t)

variable (ℓ : ℕ) [Fact ℓ.Prime] (hi : IsUnit (ℓ : k)) {A : Type} [CommRing A]
  (π : X ⟶ Spec (.of A))
local notation "Λ" => ZMod ℓ
local notation "D" f:arg => etaleModuleDirectImage.{0,0} (Λ) f
local notation "E" T:arg => unitSheaf (X := T) ℓ

/-- On the original boundary of an open in a smooth n-dimensional model, only
positive degrees r = q − (2c−1) on smooth integral strata of codimension c
are required. The stratum maps to the original model by a locally closed immersion. -/
@[expose] def SmoothLowerBoundaryStratumFiniteness (n q : ℕ) (O : X.Opens) : Prop :=
  ∀ {T : Scheme.{0}} [IsNoetherian T] [IsIntegral T] (u : T ⟶ X) [IsImmersion u]
    (d c : ℕ) [SmoothOfRelativeDimension d (u ≫ p)], 0 < c → d+c=n →
    Set.range u.base ⊆ (O : Set X)ᶜ → ∀ r : ℕ, 0 < r → r+(2*c-1)=q →
      IsConstructibleEtaleModule (Λ) (((D (u ≫ π)).rightDerived r).obj (E T))

/-- In the perverse window q+2 ≤ n, every positive degree needed on the
boundary satisfies both r < q and the intrinsic window r+2 ≤ d on the smaller
smooth stratum. Thus the same degree window can be used in dimension induction. -/
theorem smoothLowerBoundaryStratumFiniteness_of_window (n q : ℕ) (hq : q+2 ≤ n) (O : X.Opens)
    (test : ∀ {T : Scheme.{0}} [IsNoetherian T] [IsIntegral T] (u : T ⟶ X) [IsImmersion u]
      (d : ℕ) [SmoothOfRelativeDimension d (u ≫ p)], d < n → Set.range u.base ⊆ (O : Set X)ᶜ →
      ∀ r : ℕ, 0 < r → r < q → r+2 ≤ d →
        IsConstructibleEtaleModule (Λ) (((D (u ≫ π)).rightDerived r).obj (E T))) :
    SmoothLowerBoundaryStratumFiniteness k p ℓ π n q O := by
  intro T _ _ u _ d c _ hc dim inside r pos degree
  exact test u d (by omega) inside r pos (by omega) (by omega)

variable [IsAlgClosed k] [IsNoetherianRing A] [IsProper π]

include hi in
/-- Removing an arbitrary closed boundary from a smooth proper model reduces
ordinary degree q to strictly lower positive degrees on strictly lower-dimensional
smooth strata contained in that boundary. Degree zero on each stratum follows
from finite normalization and proper direct image. -/
theorem smoothProperModel_open_higherResidue_of_lowerStrata [IsIntegral X]
    (n q : ℕ) [SmoothOfRelativeDimension n p] (O : X.Opens) (ne : (O : Set X).Nonempty)
    (test : SmoothLowerBoundaryStratumFiniteness k p ℓ π n q O) :
    IsConstructibleEtaleModule (Λ) (((D (O.ι ≫ π)).rightDerived q).obj (E O.toScheme)) := by
  have : Smooth p := SmoothOfRelativeDimension.smooth n _
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  have : IsNoetherian X := ⟨⟩
  have : IsNormal (Spec (.of k)) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  have : IsNormal X := isNormal_of_smooth p
  let P (W : X.Opens) := O ≤ W → IsConstructibleEtaleModule (Λ)
    (((D (W.ι ≫ π)).rightDerived q).obj (E W.toScheme))
  suffices h : P O from h le_rfl
  apply smoothOpen_induction_on_arbitraryBoundary k p n P _ _ O ne
  · intro _
    have : IsIso (⊤ : X.Opens).ι := X.topIso.isIso_hom
    exact properResidueUnit ℓ ((⊤ : X.Opens).ι ≫ π) q
  · intro W V h nw T _ _ z _ d c hc dim sm comp ih ow
    let j := X.homOfLE h.le
    have fj : j ≫ V.ι = W.ι := Scheme.homOfLE_ι X _
    have : Nonempty W.toScheme := nw.to_subtype
    have : Nonempty V.toScheme := (nw.mono h.le).to_subtype
    have : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
    have : IsNormal V.toScheme := isNormal_of_smooth V.ι
    have : SmoothOfRelativeDimension (d+c) (V.ι ≫ p) := by rw [dim,← zero_add n]; infer_instance
    have : SmoothOfRelativeDimension d ((z ≫ V.ι) ≫ p) := by rwa [Category.assoc]
    have : Smooth ((z ≫ V.ι) ≫ p) := SmoothOfRelativeDimension.smooth d _
    have : IsNormal T := isNormal_of_smooth ((z ≫ V.ι) ≫ p)
    have fac : j ≫ V.ι ≫ π = W.ι ≫ π := by rw [←Category.assoc,fj]
    rw [←fac]
    apply smoothBoundary_openStep_higherDirectImage k ℓ hi (V.ι ≫ p) j z comp (V.ι ≫ π) d c q hc (ih (ow.trans h.le))
    intro r hr
    rw [←Category.assoc]
    by_cases zr : r=0
    · subst r
      exact (IsConstructibleEtaleModule (Λ)).prop_of_iso
        ((D ((z ≫ V.ι) ≫ π)).rightDerivedZeroIsoSelf.app (E T)).symm
        (normalStratum_properDirect k ℓ p π (z ≫ V.ι))
    · exact test (z ≫ V.ι) d c hc dim (addedBoundary_subset_originalComplement ow h.le z comp)
        r (Nat.pos_of_ne_zero zr) hr

include hi in
/-- For a specified open immersion, the lower-stratum test applies to the
rank-one residue sheaf on its original source. -/
theorem smoothProperModel_higherResidue_arbitraryBoundary_of_lowerStrata [IsIntegral X]
    (n q : ℕ) [SmoothOfRelativeDimension n p] {U : Scheme.{0}} [Nonempty U]
    (j : U ⟶ X) [IsOpenImmersion j]
    (test : SmoothLowerBoundaryStratumFiniteness k p ℓ π n q j.opensRange) :
    IsConstructibleEtaleModule (Λ) (((D (j ≫ π)).rightDerived q).obj (E U)) := by
  let O := j.opensRange
  let u := j.isoOpensRange.hom
  have : IsIso u := j.isoOpensRange.isIso_hom
  have ne : (O : Set X).Nonempty := Set.range_nonempty _
  have : Nonempty O.toScheme := ne.to_subtype
  have : IsIntegral O.toScheme := isIntegral_of_isOpenImmersion O.ι
  have : Smooth p := SmoothOfRelativeDimension.smooth n p
  have : IsNormal (Spec (.of k)) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  have : IsNormal X := isNormal_of_smooth p
  have : IsNormal O.toScheme := isNormal_of_smooth O.ι
  let e := finitePrefix_rightDerivedDirectImageIso (Λ) u (O.ι ≫ π) (E U) q ≪≫
    ((D (O.ι ≫ π)).rightDerived q).mapIso (denseResidueUnitIso ℓ u)
  have fac : u ≫ O.ι ≫ π = j ≫ π := by rw [← Category.assoc,j.isoOpensRange_hom_ι]
  rw [←fac]
  exact (IsConstructibleEtaleModule (Λ)).prop_of_iso e.symm
    (smoothProperModel_open_higherResidue_of_lowerStrata k p ℓ hi π n q O ne test)

include hi in
/-- For the supplied open immersion and any finite constant module at any
positive ℓ-power precision, the same lower-degree residue test on its original
boundary suffices. -/
theorem smoothProperModel_higherDirectImage_arbitraryBoundary_of_lowerStrata [IsIntegral X]
    (n q : ℕ) [SmoothOfRelativeDimension n p] {U : Scheme.{0}} [Nonempty U]
    (j : U ⟶ X) [IsOpenImmersion j]
    (test : SmoothLowerBoundaryStratumFiniteness k p ℓ π n q j.opensRange)
    (a : ℕ) (M : ModuleCat.{1} (ZMod (ℓ^(a+1)))) (fg : Module.Finite (ZMod (ℓ^(a+1))) M) :
    IsConstructibleEtaleModule (ZMod (ℓ^(a+1)))
      (((etaleModuleDirectImage.{0,0} (ZMod (ℓ^(a+1))) (j ≫ π)).rightDerived q).obj
        ((constantSheaf U.smallEtaleTopology (ModuleCat.{1} (ZMod (ℓ^(a+1))))).obj M)) := by
  exact rightDerived_constant_primePower_of_residue ℓ a (j ≫ π) q
    (smoothProperModel_higherResidue_arbitraryBoundary_of_lowerStrata k p ℓ hi π n q j test) M fg

end DimensionGrowth.Fourier
