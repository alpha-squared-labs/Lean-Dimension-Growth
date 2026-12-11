/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierAmbientCoverCharacter
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalSchemeBoundary

/-! Simultaneous top-degree vanishing for the marked charts of the original
Fourier fibre on the same proper model of its reduced affine closure. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n e N : ℕ}
  {S C : Set (Vec (Alg k) n)} {P : Poly (Alg k) n} (dim : affineDim S = e)
  (top : topComponent S C e) {y : Fin e → Poly (Alg k) n} {t : Fin e} {g : Poly (Alg k) e}
local notation "κ" => Alg k
local notation "T₀" => fourierComponentRing S
local notation "T₁" => fourierComponentRing C
local notation "q" => Ideal.Quotient.mkₐ (κ) (vanishingIdeal (κ) C)
local notation "φ" => (aeval (R := κ) ((q) ∘ y)).toRingHom
local notation "R" => Localization.Away g
local notation "B" => Localization.Away ((φ) g)
local notation "b" => Ideal.Quotient.factor (topComponent_minimalPrime dim top).le
local notation "v" => (algebraMap (T₁) (B)).comp (b)
local notation "s" => algebraMap (T₁) (B) ((q) P)
local notation "a₀" => Spec.algebraMap (T₁) (B) ≫ Spec.map (CommRingCat.ofHom (b))
local notation "r" => Ideal.Quotient.mk (vanishingIdeal (κ) S) P

/-- On the precise component-chart morphism into the closure, the restriction
of the ambient character sheaf and its compact top group at each precision. -/
def FourierAmbientActualChartGroup (M : FourierAmbientCoverModel (k := k) (K := κ) (r)) : Prop :=
  ∃ db : IsDomain (B), letI := db
    letI : Nontrivial (T₀) := (v).domain_nontrivial
    letI := ((algebraMap (κ) (T₀)).comp (algebraMap k (κ))).toAlgebra
    letI := ((algebraMap (T₁) (B)).comp ((algebraMap (κ) (T₁)).comp (algebraMap k (κ)))).toAlgebra
    let L n := levelSheaf (r) (finiteEtale_fibre k (T₀) (r)).1 n
    ∃ opn : IsOpenImmersion (a₀), letI := opn
      (∀ n, Nonempty ((arithmeticPullback (a₀) (ModuleCat.{0} (Level k n))).obj (L n) ≅
        levelSheaf (s) (finiteEtale_fibre k (B) (s)).1 n)) ∧
      (FourierStacksExtTopDegree (κ) e → ∀ n, Nonempty (compactCohomology ((a₀) ≫ M.base.j)
        ((arithmeticPullback (a₀) (ModuleCat.{0} (Level k n))).obj (L n)) (2*e) ≃+ ZMod (2^n)))

/-- The cohomology of the marked chart, computed with its original phase in
a fixed proper compactification of the entire reduced affine closure. -/
def FourierAmbientChartCohomology (M : FourierAmbientCoverModel (k := k) (K := κ) (r))
    : Prop := FourierAmbientActualChartGroup (y := y) (g := g) dim top M ∧
  let j := Spec.map (CommRingCat.ofHom (v)) ≫ M.base.j
  ∃ dom : IsDomain (B), letI := dom
    letI := ((algebraMap (T₁) (B)).comp ((algebraMap (κ) (T₁)).comp (algebraMap k (κ)))).toAlgebra
    ∃ opn : IsOpenImmersion j, letI := opn
      ∃ i : Spec (.of (Cover k (s))) ⟶ M.total, ∃ _oi : IsOpenImmersion i,
        IsPullback (Spec.algebraMap (B) (Cover k (s))) i j M.finiteMap ∧
        (∀ a d, Nonempty (topTwistAdicLevel (k := k) (s) j a d ≃+
          compactCohomology i (fourierCoverUnit k (s) (ZMod (2^a))) d)) ∧
        (FourierStacksTopDegree (κ) e → ∀ (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ), ψ ≠ 1 →
          IsZero ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
            (limit (topTwistAdicDiagram (k := k) (s) j (2*e)))))

theorem FourierPhaseProjectionChartData.ambientCohomology (chart : FourierPhaseProjectionChartData S C P e N top.2.1 y t g)
    (M : FourierAmbientCoverModel (k := k) (K := κ) (r)) (odd : ringChar k ≠ 2) :
    FourierAmbientChartCohomology (y := y) (g := g) dim top M := by
  have := top.2.1
  have : IsDomain (T₁) := inferInstanceAs (IsDomain (_ ⧸ vanishingIdeal (κ) C))
  have smooth := chart.smoothCover
  obtain ⟨_,_,_,_,openMap,_⟩ := chart.ambientPrincipal dim top
  obtain ⟨_,_,_,_,_,_,_,nz,_,_,_,_,domain⟩ := chart
  have db : IsDomain (B) := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors nz)
  have : IsDomain (Cover k (s)) := domain
  have eq : Spec.algebraMap (T₁) (B) ≫ Spec.map (CommRingCat.ofHom (b)) = Spec.map (CommRingCat.ofHom (v)) := by
    rw [← Spec.map_comp]; rfl
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (v))) := eq ▸ openMap
  let := ((algebraMap (T₁) (B)).comp ((algebraMap (κ) (T₁)).comp (algebraMap k (κ)))).toAlgebra
  let f := IsLocalization.Away.map (R) (B) (φ) g
  have scalar : Spec.map (CommRingCat.ofHom (v)) ≫ Spec.algebraMap (κ) (T₀) =
      Spec.map (CommRingCat.ofHom f) ≫ Spec.algebraMap (Poly (κ) e) (R) ≫ Spec.algebraMap (κ) (Poly (κ) e) := by
    simp only [Spec.algebraMap,← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    change algebraMap (T₁) (B) ((b) (algebraMap (κ) (T₀) c)) =
      f (algebraMap (Poly (κ) e) (R) (MvPolynomial.C c))
    dsimp only [f,IsLocalization.Away.map]
    rw [IsLocalization.map_eq]
    simp
    rfl
  have := smooth.2.2.1
  have : SmoothOfRelativeDimension e (Spec.algebraMap (B) (Cover k (s)) ≫
      Spec.map (CommRingCat.ofHom (v)) ≫ Spec.algebraMap (κ) (T₀)) := by
    rw [scalar]
    exact smooth.1
  have : Nontrivial (T₀) := (v).domain_nontrivial
  let := ((algebraMap (κ) (T₀)).comp (algebraMap k (κ))).toAlgebra
  have over (x : k) : (v) (algebraMap k (T₀) x) = algebraMap k (B) x := rfl
  let L n := levelSheaf (r) (finiteEtale_fibre k (T₀) (r)).1 n
  let pull (n : ℕ) (f : Spec (.of (B)) ⟶ Spec (.of (T₀))) :=
    (arithmeticPullback f (ModuleCat.{0} (Level k n))).obj (L n)
  let cmp n := eqToIso (congrArg (pull n) eq)
  constructor
  · refine ⟨db,openMap,?_,?_⟩
    · intro n
      exact ⟨cmp n ≪≫ fourierAmbientLevelPullback (r) (v) over (s) rfl n⟩
    · intro degree n
      let H := extensionByZero ((a₀) ≫ M.base.j) (Level k n) ⋙
        sheafCompose M.base.Xbar.smallEtaleTopology (forget₂ (ModuleCat.{0} (Level k n)) AddCommGrpCat.{0}) ⋙
        Sheaf.functorH.{0} _ (2*e)
      exact (M.restrictedTopLevel (r) (v) over (s) rfl _ (congrArg (· ≫ M.base.j) eq) e degree n).map
        fun group ↦ (H.mapIso (cmp n)).addCommGroupIsoToAddEquiv.trans group
  obtain ⟨i,oi,sq,shapiro⟩ := M.compactShapiro (r) (v) (s) rfl
  exact ⟨db,inferInstance,i,oi,sq,shapiro,fun degree ι ψ nt ↦ M.topDegree (r) (v) (s) rfl e odd degree ι ψ nt⟩

end DimensionGrowth
