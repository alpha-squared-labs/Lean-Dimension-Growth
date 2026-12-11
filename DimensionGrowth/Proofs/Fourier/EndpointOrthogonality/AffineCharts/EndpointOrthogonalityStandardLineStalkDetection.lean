/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityStandardLineGeometricFibre

/-! The original relative standard-line sheaf over any parameter scheme.
Every geometric-fibre group in the proper base-change comparison vanishes.
Monicity on a conservative family of geometric stalks therefore suffices for
the higher image to vanish. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections ArtinSchreierTwist
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] {k Λ : Type} [Field k] [Fintype k] [Algebra k K]
  [Field Λ] [Finite Λ] [CharP Λ 2] (ψ : AddChar k Λ) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
local notation "M" => ModuleCat.{0} Λ
local notation "L" A:arg => characterSheaf (X : Polynomial A) (finiteEtale_fibre k (Polynomial A) X).1 ψ
local notation "E" => (extensionByZero (standardLineProjectiveCompactification K).j Λ).obj (L K)
local notation "secs" X:arg => (sheafSections (Scheme.smallEtaleTopology X) M).obj (op (baseObject X))
variable {V Y : Scheme.{0}} {g : Y ⟶ Spec (.of K)} {a : V ⟶ (standardLineProjectiveCompactification K).Xbar} {p : V ⟶ Y}
  (square : IsPullback a p (standardLineProjectiveCompactification K).p g)
local notation "F" => (arithmeticPullback a M).obj (E)
include K square odd nt

/-- The target of the actual geometric stalk-to-fibre map is zero for each
algebraically closed point of any parameter scheme and every cohomological degree. -/
theorem standardLineParameter_geometricFibre_isZero (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    (s : Spec (.of Ω) ⟶ Y) (d : ℕ) :
    IsZero (((secs (pullback p s)).rightDerived d).obj
      ((arithmeticPullback (pullback.fst p s) M).obj (F))) := by
  let φ := (Spec.preimage (s ≫ g)).hom
  let : Algebra K Ω := φ.toAlgebra
  let : Algebra k Ω := (φ.comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq' rfl
  have : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)⟩
  have C := (IsPullback.of_hasPullback p s).paste_horiz square
  have w : Spec.map (CommRingCat.ofHom (algebraMap K Ω)) = s ≫ g := Spec.map_preimage _
  rw [← w] at C
  let t := pullback.snd p s
  let b := pullback.fst p s
  let G := (arithmeticPullback (b ≫ a) M).obj (E)
  have van := standardLineGeometricHigher_isZero K Ω ψ odd nt C d
  let e := ((arithmeticPullbackComp M b a).app (E))
  let z := (Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).sheafFiber.map_isZero van
  exact (z.of_iso (EtaleBaseChange.pointHigherPush t G d).symm).of_iso
    (((secs (pullback p s)).rightDerived d).mapIso e).symm

/-- At geometric parameters the canonical stalk-to-fibre map is zero. -/
theorem standardLineParameter_stalkToFibre_eq_zero (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    (s : Spec (.of Ω) ⟶ Y) (d : ℕ) : EtaleBaseChange.stalkToFibre p (F) s d = 0 :=
  (standardLineParameter_geometricFibre_isZero K ψ odd nt square Ω s d).eq_of_tgt _ _

/-- Monicity of the proper comparison on algebraically closed geometric stalks
is precisely the remaining condition for relative vanishing. -/
theorem standardLineParameter_higher_zero_iff_mono (d : ℕ) :
    IsZero (((EtaleBaseChange.push p Λ).rightDerived d).obj (F)) ↔
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Y),
        Mono (EtaleBaseChange.stalkToFibre p (F) s d) := by
  constructor
  · intro zero Ω _ _ s
    exact ((Scheme.pointSmallEtale s).sheafFiber.map_isZero zero).mono _
  · intro monic
    let o (y : Y) := AlgebraicClosure (Y.residueField y)
    let s (y : Y) : Spec (.of (o y)) ⟶ Y :=
      (Scheme.SpecToEquivOfField (o y) Y).symm
        ⟨y, CommRingCat.ofHom (algebraMap (Y.residueField y) (o y))⟩
    have pts := Scheme.isConservative_pointSmallEtale s (by
      ext y
      simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
      exact ⟨y,default,by simp [s, Scheme.SpecToEquivOfField]⟩)
    apply ((pts.jointlyReflectIsomorphisms M).isZero_iff).mpr
    rintro ⟨_,⟨y⟩⟩
    have := monic (o y) (s y)
    exact IsZero.of_mono (EtaleBaseChange.stalkToFibre p (F) (s y) d)
      (standardLineParameter_geometricFibre_isZero K ψ odd nt square (o y) (s y) d)

end DimensionGrowth.EndpointOrthogonality
