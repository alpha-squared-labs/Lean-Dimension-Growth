/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericDenseOpenImages
public import DimensionGrowth.Proofs.Fourier.Perverse.Stratification.FourierPerverseHigherStratifiedBoundary
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesAPI
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedDirectImageComposition
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.SmoothStratumOfClosed

/-! Ordinary cohomology on a generically dense open in a smooth proper
model of a family of curves. The boundary may be singular or inseparable
on the generic fibre. Each smooth absolute stratum of the boundary is
closed in the original proper model after shrinking the base. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Stacks.EtaleCohomology
  Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

local notation "Λ" => ZMod 2
local notation "A" T:arg => EtaleModules.{0,0} (Λ) T
local notation "D" f:arg => etaleModuleDirectImage.{0,0} (Λ) f
local notation "I" f:arg => etaleModuleInverseImage.{0,0} (Λ) f
local notation "E" T:arg => unitSheaf (X := T) 2
local notation "Con" => IsConstructibleEtaleModule (Λ)
local notation "H" T:arg q:arg => DerivedCategory.Plus.homologyFunctor (A T) q

private theorem unit_constructible (T : Scheme.{0}) [IsNoetherian T] : (Con) (E T) := by
  let B := BigEtaleSite.containing T
  have h := BigEtaleSite.contains_containing T
  let M := ModuleCat.of (Λ) (ULift.{1} (Λ))
  have fg : Module.Finite (Λ) M := Module.Finite.equiv (ULift.moduleEquiv (R:=Λ) (M:=Λ)).symm
  have : CompactSpace (B.obj T h).obj := inferInstanceAs (CompactSpace T)
  have : IsLocallyNoetherian T := IsNoetherian.toIsLocallyNoetherian
  have : QuasiSeparatedSpace (B.obj T h).obj := inferInstanceAs (QuasiSeparatedSpace T)
  exact (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf (Λ) B h _).mpr
    (isConstructibleEtaleModule_constantSheaf_of_finite B (B.obj T h) (Λ) M fg)

/-- A locally closed stratum with zero-dimensional generic fibre in a proper
model has constructible ordinary direct images in every degree on one base open. -/
theorem genericOrdinaryImages_properBoundaryStratum {T X S : Scheme.{0}}
    [IsNoetherian S] [IsIntegral S] (π : X ⟶ S) [IsProper π] (u : T ⟶ X)
    [IsImmersion u] [QuasiCompact u] (F : A T) (c : (Con) F)
    (dim : topologicalKrullDim ((u ≫ π).fiber (genericPoint S)) ≤ 0) :
    HasGenericOrdinaryImages (Λ) (𝟙 S) (u ≫ π) F := by
  obtain ⟨B,nb,closed⟩ := exists_generic_closedImmersion_of_fiberDimension_le_zero π u dim
  let f := u ≫ π
  have : IsProper (f ∣_ B) := by
    dsimp only [f]
    rw [morphismRestrict_comp]
    infer_instance
  let U := f ⁻¹ᵁ B
  have : IsLocallyNoetherian S := IsNoetherian.toIsLocallyNoetherian
  have : TopologicalSpace.NoetherianSpace B.toScheme := B.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IsNoetherian B.toScheme := ⟨⟩
  refine ⟨B,nb,fun q ↦ ?_⟩
  change (Con) ((I B.ι).obj (((D f).rightDerived q).obj F))
  exact (Con).prop_of_iso (openBaseChange_higherDirectImage (Λ) f B.ι U.ι (f ∣_ B)
    (isPullback_morphismRestrict f B).flip F q).symm (proper_higherDirectImage_constructible (Λ)
      (f ∣_ B) _ (isConstructibleEtaleModule_etaleModuleInverseImage (Λ) U.ι F c) q)

private theorem transfer_rows {T U S : Scheme.{0}} (f : T ⟶ S) (g : U ⟶ S) (F : A T) (G : A U)
    (e : ∀ q : ℕ, ((D f).rightDerived q).obj F ≅ ((D g).rightDerived q).obj G)
    (good : HasGenericOrdinaryImages (Λ) (𝟙 S) f F) : HasGenericOrdinaryImages (Λ) (𝟙 S) g G := by
  obtain ⟨W,nw,rows⟩ := good
  exact ⟨W,nw,fun q ↦ (Con).prop_of_iso ((I ((𝟙 S) ⁻¹ᵁ W).ι).mapIso (e q)) (rows q)⟩

private theorem boundary_dim {P T S : Scheme.{0}} [TopologicalSpace.NoetherianSpace P]
    (π : P ⟶ S) (s : S) (O : P.Opens) (u : T ⟶ P) [IsImmersion u]
    (inside : Set.range u.base ⊆ (O : Set P)ᶜ) (dim : topologicalKrullDim (π.fiber s) ≤ 1)
    (dense : Dense (Subtype.val ⁻¹' (O : Set P) : Set (π ⁻¹' {s}))) :
    topologicalKrullDim ((u ≫ π).fiber s) ≤ 0 := by
  let g : ((u ≫ π) ⁻¹' {s}) → (π ⁻¹' {s}) := fun x ↦ ⟨u x.1,x.2⟩
  rw [IsHomeomorph.topologicalKrullDim_eq _ ((u ≫ π).fiberHomeo s).isHomeomorph]
  rw [IsHomeomorph.topologicalKrullDim_eq _ (π.fiberHomeo s).isHomeomorph] at dim
  have lt := topologicalKrullDim_lt_of_isClosed_of_interior_eq_empty
    ((O.isOpen.preimage continuous_subtypeVal).isClosed_compl) dense.interior_compl dim (g := g)
    ((u.isEmbedding.isInducing.comp IsInducing.subtypeVal).codRestrict (fun x ↦ (g x).2))
    (by rintro _ ⟨t,rfl⟩; exact inside (Set.mem_range_self t.1))
  generalize topologicalKrullDim ((u ≫ π) ⁻¹' {s}) = d at lt ⊢
  cases d with
  | bot => exact bot_le
  | coe x =>
    have hx : x < (1 : ℕ∞) := by exact_mod_cast lt
    exact_mod_cast (Order.le_of_lt_succ hx : x ≤ 0)

variable (k : Type) [Field k] [IsAlgClosed k] [NeZero (2 : k)]

private theorem generic_smooth_boundary_step {U X T S : Scheme.{0}} [Nonempty U]
    [IsNormal X] [IsIntegral X] [IsNoetherian T] [IsNoetherian S] [IsIntegral S]
    (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (f : X ⟶ S) [LocallyOfFiniteType f] [QuasiCompact f]
    (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j] (z : T ⟶ X) [IsClosedImmersion z]
    (comp : Set.range j.base = (Set.range z.base)ᶜ) (d c : ℕ) (pos : 0 < c)
    (p : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension (d+c) p] [SmoothOfRelativeDimension d (z ≫ p)]
    (ambient : HasGenericOrdinaryImages (Λ) (𝟙 S) f (E X))
    (boundary : HasGenericOrdinaryImages (Λ) (𝟙 S) (z ≫ f) (E T)) :
    HasGenericOrdinaryImages (Λ) (𝟙 S) (j ≫ f) (E U) := by
  let h := 2*c-1
  have hp : 0 < h := by dsimp [h]; omega
  have eq : h+1=2*c := by dsimp [h]; omega
  have hi := isUnit_iff_ne_zero.mpr (NeZero.ne (2:k))
  obtain ⟨⟨critical⟩,above⟩ := smoothBoundary_higherDirectImage_purity k 2 hi p j z comp d c h hp eq
  let A₀ := (DerivedCategory.Plus.singleFunctor (A U) 0).obj (E U)
  let M := (D j).rightDerivedFunctorPlus.obj A₀
  have cmp (b : ℕ) : (H X (b:ℤ)).obj M ≅ ((D j).rightDerived b).obj (E U) :=
    ((Stacks.DerivedIndexing.rightDerivedIso (D j) b).app (E U)).symm
  obtain ⟨e,de⟩ := exists_sourceDimension_bound (j ≫ f ≫ s)
  have : A₀.IsGE 0 := inferInstanceAs (((DerivedCategory.Plus.singleFunctor (A U) 0).obj (E U)).IsGE 0)
  have ge : M.IsGE 0 := (D j).isGE_rightDerivedFunctorPlus_obj _ 0
  obtain ⟨B,nb,good⟩ := exists_generic_directImage_complex_window (Λ) (𝟙 S) f M 0 (e+e) ge (by
    intro t lo _
    obtain ⟨b,rfl⟩ : ∃ b : ℕ, (b:ℤ)=t := ⟨t.toNat,Int.toNat_of_nonneg lo⟩
    by_cases bottom : b=0
    · subst b
      exact transfer_rows f f _ _ (fun q ↦ ((D f).rightDerived q).mapIso
        (cmp 0 ≪≫ (D j).rightDerivedZeroIsoSelf.app (E U) ≪≫ denseResidueUnitIso 2 j).symm) ambient
    by_cases top : b=h
    · subst b
      exact transfer_rows (z ≫ f) f _ _ (fun q ↦ (finitePrefix_rightDerivedDirectImageIso (Λ) z f (E T) q) ≪≫
        ((D f).rightDerived q).mapIso (cmp h ≪≫ critical).symm) boundary
    have zero : IsZero ((H X (b:ℤ)).obj M) := by
      apply IsZero.of_iso _ (cmp b)
      by_cases high : h < b
      · exact above b high
      · exact smoothBoundary_higherDirectImage_isZero k 2 hi p j z comp d c b (by omega) (by omega)
    have : (IsConstructibleEtaleModule (X := S) (Λ)).IsSerreClass := constructibleSerre (Λ) S
    refine ⟨⊤,Set.univ_nonempty,fun q ↦ ?_⟩
    exact isConstructibleEtaleModule_etaleModuleInverseImage (Λ) _ _
      ((Con).prop_of_isZero (((D f).rightDerived q).map_isZero zero)))
  refine ⟨B,nb,fun q ↦ ?_⟩
  by_cases low : q ≤ e+e
  · let iso := (Stacks.DerivedIndexing.rightDerivedIso (D (j ≫ f)) q).app (E U) ≪≫
      (H S (q:ℤ)).mapIso ((etaleModuleDerivedDirectImageComp.{0,0} (Λ) j f _ rfl).app A₀)
    exact (Con).prop_of_iso ((I ((𝟙 S) ⁻¹ᵁ B).ι).mapIso iso.symm) (good q (by exact_mod_cast low))
  · have : (IsConstructibleEtaleModule (X := S) (Λ)).IsSerreClass := constructibleSerre (Λ) S
    apply isConstructibleEtaleModule_etaleModuleInverseImage
    exact (Con).prop_of_isZero (ordinaryModuleImage_zero_above_twice_dimension k (Λ) (j ≫ f)
      (j ≫ f ≫ s) e de 1 (by simpa using ZMod.natCast_self 2) (E U) q (lt_of_not_ge low))

/-- On an absolutely smooth integral proper model of a generic curve,
all ordinary direct images of the constant binary sheaf on any open dense
in its generic fibre are constructible together on a nonempty base open. -/
theorem genericCurveImages_smoothProperModel_open {X S : Scheme.{0}} [IsIntegral X] [IsIntegral S]
    (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s] (π : X ⟶ S) [IsProper π]
    (n : ℕ) [SmoothOfRelativeDimension n (π ≫ s)] (O : X.Opens) (ne : (O : Set X).Nonempty)
    (dim : topologicalKrullDim (π.fiber (genericPoint S)) ≤ 1)
    (dense : Dense (Subtype.val ⁻¹' (O : Set X) : Set (π ⁻¹' {genericPoint S}))) :
    HasGenericOrdinaryImages (Λ) (𝟙 S) (O.ι ≫ π) (E O.toScheme) := by
  let p := π ≫ s
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace s
  have : IsNoetherian S := ⟨⟩
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsNoetherian X := ⟨⟩
  have : Smooth p := SmoothOfRelativeDimension.smooth n _
  have : IsNormal (Spec (.of k)) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  have : IsNormal X := isNormal_of_smooth p
  let P (W : X.Opens) := O ≤ W → HasGenericOrdinaryImages (Λ) (𝟙 S) (W.ι ≫ π) (E W.toScheme)
  suffices h : P O from h le_rfl
  apply smoothOpen_induction_on_arbitraryBoundary k p n P _ _ O ne
  · intro _
    let V := (⊤ : X.Opens)
    have : IsIso V.ι := X.topIso.isIso_hom
    have : TopologicalSpace.NoetherianSpace V.toScheme := V.ι.isOpenEmbedding.isInducing.noetherianSpace
    have : IsLocallyNoetherian V.toScheme := LocallyOfFiniteType.isLocallyNoetherian V.ι
    have : IsNoetherian V.toScheme := ⟨⟩
    exact ⟨⊤,Set.univ_nonempty,fun q ↦ isConstructibleEtaleModule_etaleModuleInverseImage (Λ) _ _
      (proper_higherDirectImage_constructible (Λ) (V.ι ≫ π) _ (unit_constructible _) q)⟩
  · intro W V h nw T _ _ z _ d c hc dc sm comp ih ow
    let j := X.homOfLE h.le
    have : Nonempty W.toScheme := nw.to_subtype
    have : Nonempty V.toScheme := (nw.mono h.le).to_subtype
    have : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
    have : IsNormal V.toScheme := isNormal_of_smooth V.ι
    have : SmoothOfRelativeDimension (d+c) (V.ι ≫ p) := by rw [dc,← zero_add n]; infer_instance
    have : SmoothOfRelativeDimension d (z ≫ V.ι ≫ p) := sm
    have bd := boundary_dim π _ O (z ≫ V.ι) (addedBoundary_subset_originalComplement ow h.le z comp) dim dense
    have good := genericOrdinaryImages_properBoundaryStratum π (z ≫ V.ι) (E T) (unit_constructible T) bd
    rw [Category.assoc] at good
    have step := generic_smooth_boundary_step k s (V.ι ≫ π) j z comp d c hc (V.ι ≫ p) (ih (ow.trans h.le)) good
    rwa [←Category.assoc, Scheme.homOfLE_ι] at step

end DimensionGrowth.Fourier
