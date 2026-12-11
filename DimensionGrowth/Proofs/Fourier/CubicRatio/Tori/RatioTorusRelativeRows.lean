/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularTernaryCentreStalk
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioRationalLerayRows
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactAmplitude

/-! Detect the actual higher rows of the compact Leray diagram on Cartesian
geometric fibres. The binary exponent in the rational criterion is common
to the points and to the precisions. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.RatioLeray
open EndpointOrthogonality EtaleCompactSections EtaleBaseChange EtaleLinearHom DimensionGrowth.Fourier
set_option maxHeartbeats 600000
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The chosen algebraically closed geometric point over a scheme point. -/
abbrev closurePoint (Y : Scheme.{0}) (y : Y) : Spec (.of (AlgebraicClosure (Y.residueField y))) ⟶ Y :=
  (Scheme.SpecToEquivOfField (AlgebraicClosure (Y.residueField y)) Y).symm
    ⟨y,CommRingCat.ofHom (algebraMap (Y.residueField y) (AlgebraicClosure (Y.residueField y)))⟩

variable {R : Type} [CommRing R] {X Y : Scheme.{0}} {f : X ⟶ Y} (C : TauCeti.Compactification f)
    {J : Type} [SmallCategory J] (T : J ⥤ ModSheaf X R)
    (binary : ∀ i, ∃ n : ℕ, (2^n : ℕ) • 𝟙 (T.obj i) = 0)
local notation "E" y:arg => AlgebraicClosure (Y.residueField y)
local notation "row" q:arg => T ⋙ chartCompactHigherImage C R q
local notation "H" j:arg q:arg => fourierCompactModuleFunctor j R q
variable (V : Y → Scheme.{0}) (v : ∀ y : Y, V y ⟶ X)
    (p : ∀ y : Y, V y ⟶ Spec (.of (AlgebraicClosure (Y.residueField y))))
    (sq : ∀ y : Y, IsPullback (v y) (p y) f (closurePoint Y y)) (D : ∀ y : Y, TauCeti.Compactification (p y))
local notation "group" y:arg i:arg q:arg => (H (D y).j q).obj
  ((arithmeticPullback (v y) (ModuleCat.{0} R)).obj (T.obj i))

include sq binary D in
/-- Rational vanishing of an actual compact higher-image diagram is
equivalent to uniform binary torsion of the compact groups of its geometric
fibres. Every geometric fibre may use its own chosen compactification. -/
theorem compactRow_zero_iff_geometricFibres (q : ℕ) :
    IsZero ((binaryDenominators _).Q.obj (row q)) ↔
      ∃ b : ℕ, ∀ y i (w : group y i q), (2^b : ℕ) • w = 0 := by
  let Φ (y : Y) := (Scheme.pointSmallEtale (closurePoint Y y)).sheafFiber (A:=ModuleCat.{0} R)
  have inst (y : Y) : (Φ y).Additive := (Φ y).additive_of_preserves_binary_products
  let compare (y : Y) (i : J) := (RegularTernaryCentre.compactHigherStalk_onFibre (sq y) C (D y) T
    (fun i ↦ by obtain ⟨n,h⟩ := binary i; exact ⟨2^n,pow_pos (by decide) _,h⟩) i q).some
  have pts := Scheme.isConservative_pointSmallEtale (fun y : Y ↦ closurePoint Y y) (by
    ext y
    simp only [Set.mem_iUnion,Set.mem_range,Set.mem_univ,iff_true]
    exact ⟨y,default,by simp [closurePoint,Scheme.SpecToEquivOfField]⟩)
  rw [binaryLocalization_isZero_iff]
  apply exists_congr
  intro b
  constructor
  · intro kill y i w
    obtain ⟨x,rfl⟩ := (compare y i).surjective w
    rw [← map_nsmul]
    suffices h : (2^b : ℕ) • x = 0 by rw [h,map_zero]
    let F := (evaluation J (ModSheaf Y R)).obj i ⋙ Φ y
    have z : (2^b : ℕ) • 𝟙 (F.obj (row q)) = 0 := by
      simpa only [F.map_nsmul,F.map_id,F.map_zero] using congrArg (fun h ↦ F.map h) kill
    exact ConcreteCategory.congr_hom z x
  · intro kill
    apply NatTrans.ext
    funext i
    apply (pts.jointlyReflectIsomorphisms (ModuleCat.{0} R)).jointlyFaithful.map_injective
    rintro ⟨_,⟨y⟩⟩
    change (Φ y).map ((2^b : ℕ) • 𝟙 ((row q).obj i)) = (Φ y).map 0
    rw [(Φ y).map_nsmul,(Φ y).map_id,(Φ y).map_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    change (2^b : ℕ) • w = 0
    apply (compare y i).injective
    rw [map_nsmul,map_zero]
    exact kill y i _

include sq binary D in
/-- The rows above twice the relative geometric dimension vanish for
arbitrary binary coefficient diagrams, prior to choosing an additive
character or a precision. -/
theorem compactRow_zero_above_fibreDimension (e q : ℕ) (above : 2*e < q)
    (odd : ∀ y : Y, (2 : E y) ≠ 0) (dim : ∀ y, topologicalKrullDim (V y) ≤ e) :
    IsZero ((binaryDenominators _).Q.obj (row q)) := by
  apply (compactRow_zero_iff_geometricFibres C T binary V v p sq D q).mpr
  refine ⟨0,fun y i w ↦ ?_⟩
  let : NeZero (2:E y) := ⟨odd y⟩
  obtain ⟨n,kill⟩ := binary i
  have van : Subsingleton (group y i q) := fourierCompactCohomology_above_dimension (D y).j (D y).p _
    (coefficientAnnihilator_map (arithmeticPullback (v y) (ModuleCat.{0} R)) kill) (dim y) above
  exact @Subsingleton.elim _ van _ _

end DimensionGrowth.RatioLeray
