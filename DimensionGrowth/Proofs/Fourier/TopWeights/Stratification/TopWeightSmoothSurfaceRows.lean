/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightSelectedTwoCurveSurface

/-! For a smooth integral relative surface, split off one affine-line
coordinate on a chart deciding the actual selector, then restore its
one-dimensional boundary. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Topology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier KummerSign DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace qsNoetherian
attribute [local irreducible] characterOrder characterCoefficientField

variable {k K A : Type} [Field k] [Fintype k] [Field K] [Fintype K] [CommRing A] [Nontrivial A] [Algebra k A]
    (r u : A) (unit : IsUnit u) (two : IsUnit (2:A)) (et : Algebra.Etale A (Cover u))
    (C : OpenClosedCut (Spec (.of A))) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2)
    {X S : Scheme.{0}} [IsNoetherian X] [IsIntegral X] [IsIntegral S] [IsNormal S] [IsAffine S]
    (f : S ⟶ Spec (.of K)) [LocallyOfFiniteType f] (s : X ⟶ Spec (.of A))
    (g : X ⟶ S) [IsSeparated g] (J : CompactificationOf (Over.mk g))
local notation "O" => ↥(characterOrder ι ψ)
local notation "D" => selectedOrderDiagram r u C ι ψ et
local notation "pull" z:arg => etaleModuleInverseImage.{0,0} (O) (z)
local notation "line" => 𝔸(ULift (Fin 1); S)

include unit two odd in
/-- A smooth integral family of relative dimension d+1 reduces to the
selected compact rows in generic dimension at most d, on arbitrary
sources and parameter opens. -/
theorem selectedOrderRows_smoothSucc (d : ℕ) [SmoothOfRelativeDimension (d+1) g]
    (lower : SelectedRowsInDimension r u et C ι ψ K d) :
    denseCompactOrderRows ι ψ f g J ((D) ⋙ pull s) := by
  have : Smooth g := SmoothOfRelativeDimension.smooth (d+1) _
  obtain ⟨W,⟨x,hx⟩,test⟩ := EtaleCompactSections.constructibleCuts_genericOpen C.opens s
  have : Nonempty W.toScheme := ⟨⟨x,hx⟩⟩
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  have : SmoothOfRelativeDimension (d+1) (W.ι ≫ g) := SmoothOfRelativeDimension.etale_comp (d+1) W.ι g
  obtain ⟨U,aff,⟨w,hw⟩,p,sm,dom,fac⟩ := Fourier.exists_dominant_smoothCoordinate d (W.ι ≫ g)
  have : IsAffine U.toScheme := aff
  have : Nonempty U.toScheme := ⟨⟨w,hw⟩⟩
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  have : IsNormal X := isNormal_of_smooth g
  have : IsNormal W.toScheme := isNormal_of_isOpenImmersion W.ι
  have : IsNormal U.toScheme := isNormal_of_isOpenImmersion U.ι
  let R := (Γ(U.toScheme,⊤) : Type)
  let z := U.toScheme.isoSpec.inv
  let j := z ≫ U.ι ≫ W.ι
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (U.toScheme.isoSpec.inv ≫ U.ι ≫ W.ι))
  have : IsLocallyNoetherian X := @IsNoetherian.toIsLocallyNoetherian X inferInstance
  have : IsLocallyNoetherian (Spec (.of R)) := isLocallyNoetherian_of_isOpenImmersion j
  have : IsNoetherianRing R := isLocallyNoetherian_Spec.mp ‹IsLocallyNoetherian (Spec (.of R))›
  have : Nonempty (Spec (.of R)) := ⟨U.toScheme.isoSpec.hom ⟨w,hw⟩⟩
  have : IsIntegral (Spec (.of R)) := isIntegral_of_isOpenImmersion U.toScheme.isoSpec.inv
  have : IsDomain R := (affine_isIntegral_iff (.of R)).mp inferInstance
  have : IsNormal (Spec (.of R)) := isNormal_of_isOpenImmersion U.toScheme.isoSpec.inv
  let raw : A →+* R := (Spec.preimage (j ≫ s)).hom
  let : Algebra k R := (raw.comp (algebraMap k A)).toAlgebra
  let φ : A →ₐ[k] R := {raw with commutes' := fun _ ↦ rfl}
  let v := Spec.map (CommRingCat.ofHom φ.toRingHom)
  have eq : v=j ≫ s := Spec.map_preimage _
  have decide (Q) (mem : Q∈C.opens) : (∀ y, v y∈Q) ∨ (∀ y, v y∉Q) := by
    rw [eq]
    exact (test Q mem).imp (fun yes y ↦ yes (j y) (U.ι (z y)).property) (fun no y ↦ no (j y) (U.ι (z y)).property)
  let h := (line) ↘ S
  have : SmoothOfRelativeDimension 1 h := AffineSpace.smoothOfRelativeDimension_fin 1
  have : Smooth h := SmoothOfRelativeDimension.smooth 1 _
  have : IsNormal (line) := isNormal_of_smooth h
  let B := BigEtaleSite.ofSet ({S,(line),Spec (.of R)} : Set Scheme.{0})
  let S' := B.obj S (BigEtaleSite.contains_ofSet _ (by simp))
  let M := B.obj (line) (BigEtaleSite.contains_ofSet _ (by simp))
  let hR : B.Contains (Spec (.of R)) := BigEtaleSite.contains_ofSet _ (by simp)
  let t : B.obj (Spec (.of R)) hR ⟶ M := ObjectProperty.homMk (z ≫ p)
  let h' : M ⟶ S' := ObjectProperty.homMk h
  have : IsIntegral S'.obj := ‹IsIntegral S›
  have : IsNormal S'.obj := ‹IsNormal S›
  have : IsAffine S'.obj := ‹IsAffine S›
  have : IsIntegral M.obj := inferInstanceAs (IsIntegral (line))
  have : IsNormal M.obj := ‹IsNormal (line)›
  have : IsAffine M.obj := inferInstanceAs (IsAffine (line))
  have : SmoothOfRelativeDimension d (B.inclusion.map t) := SmoothOfRelativeDimension.etale_comp d U.toScheme.isoSpec.inv p
  have : SmoothOfRelativeDimension 1 (B.inclusion.map h') := ‹SmoothOfRelativeDimension 1 h›
  have same : B.inclusion.map t ≫ B.inclusion.map h'=j ≫ g := by
    change (z ≫ p) ≫ h = (z ≫ U.ι ≫ W.ι) ≫ g
    simp only [Category.assoc,show p ≫ h=U.ι ≫ W.ι ≫ g from fac]
  have chart (N : CompactificationOf (Over.mk (B.inclusion.map t ≫ B.inclusion.map h'))) :
      denseCompactOrderRows ι ψ f (B.inclusion.map t ≫ B.inclusion.map h') N ((D) ⋙ pull v) :=
    selectedOrderRows_innerOuterCurve φ r u unit two et C ι ψ odd B hR t h' f d lower decide N
  rw [same,eq] at chart
  have dense : Dense (Set.range j.base) := j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  have dim := topologicalKrullDim_fiber_le_of_smoothOfRelativeDimension (d+1) g (genericPoint S)
  apply selectedOrderRows_of_denseOpenDimensionStep r u et C ι ψ f s g J d j (J.restrictOpen j) dense dim _ (chart _)
  intro Z c _ _ low
  have : LocallyOfFiniteType c := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType c).mp inferInstance).2
  exact lower f (c ≫ s) (c ≫ g) _ low

include unit two odd in
/-- For a smooth integral relative surface, all compact degrees of any
actual selected coefficient tower have finite lisse levels and realizable
marked stalks on one nonempty affine parameter open. -/
theorem selectedOrderRows_smoothIntegralSurface [SmoothOfRelativeDimension 2 g] :
    denseCompactOrderRows ι ψ f g J ((D) ⋙ pull s) := by
  apply selectedOrderRows_smoothSucc r u unit two et C ι ψ odd f s g J 1
  exact selectedRowsInDimension_one r u unit two et C ι ψ odd

end DimensionGrowth.Deligne
