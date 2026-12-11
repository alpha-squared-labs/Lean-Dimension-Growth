/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptCartesian
public import DimensionGrowth.Proofs.Fourier.CubicRatio.DeterminantCharts.RatioDeterminantPhaseBound
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularTernaryCentreGraphCompact
public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarDilationGraphBound
public import TauCeti.RingTheory.FiniteType.PointSeparation
import all DimensionGrowth.Proofs.Fourier.CubicRatio.DeterminantCharts.RatioDeterminantPhaseBound

/-! The public rank on a principal open with a regular fractional phase
and an invertible polynomial Kummer function. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.RatioLeray
open RegularTernaryCentre BettiPhaseGraph KummerSign
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000
variable {k : Type} [Field k] [Fintype k] {n : ℕ}
local notation "K" => Alg k
variable (D N U : Poly (Alg k) n)
local notation "S" => Localization.Away D
local notation "inc" => algebraMap (Poly (K) n) (S)
local notation "r" => chartFraction D N
local notation "u" => (inc) U

/-- The joint graph on D≠0 is the graph in the original localized spatial
algebra. The two functions need only have their stated values on that open. -/
theorem scalarPrincipal_graph {A : Set (Vec (Alg k) n)} {f w : Vec (Alg k) n → Alg k}
    (dom : ∀ x, x ∈ A ↔ eval x D ≠ 0) (phase : ∀ x ∈ A, eval x D * f x = eval x N)
    (unit : ∀ x ∈ A, w x = eval x U) : graph A f w = chartGraphPoints D ![r,u] := by
  let t (i : Fin n) := (inc) (X i)
  have base (g : (S) →ₐ[K] K) (F : Poly (K) n) : g ((inc) F) = eval (g ∘ t) F := by
    let a := g.comp (Algebra.algHom (K) (Poly (K) n) (S))
    have h : a = aeval (g ∘ t) := by
      apply MvPolynomial.algHom_ext
      intro i
      change g ((inc) (X i)) = (aeval (g ∘ t)) (X i)
      rw [aeval_X]
      rfl
    change a F = _
    rw [h,aeval_eq_eval]
  have inside (g : (S) →ₐ[K] K) : g ∘ t ∈ A := (dom _).mpr
    ((base g D) ▸ ((IsLocalization.Away.algebraMap_isUnit («S»:=S) D).map g).ne_zero)
  have read (g : (S) →ₐ[K] K) : g ∘ chartGraphCoordinates D ![r,u] = sectionPoint f w (g ∘ t) := by
    funext j
    cases j using Fin.addCases with
    | left i => simp [chartGraphCoordinates,sectionPoint,t]
    | right i =>
      simp only [Function.comp_apply,chartGraphCoordinates,sectionPoint,Fin.append_right]
      fin_cases i
      · change g (r) = f (g ∘ t)
        apply mul_left_cancel₀ ((dom _).mp (inside g))
        rw [phase _ (inside g),←base g D,←map_mul,chartFraction_equation,base]
      · exact (base g U).trans (unit _ (inside g)).symm
  ext z
  constructor
  · intro hz
    let y := front (n:=2) z
    have un : IsUnit (aeval y D) := by rw [aeval_eq_eval]; exact ((dom y).mp hz.1).isUnit
    let g : (S) →ₐ[K] K := IsLocalization.Away.liftAlgHom D un
    have recover : g ∘ t = y := funext fun i ↦ (IsLocalization.Away.lift_eq D un (X i)).trans (aeval_X _ _)
    exact ⟨g,(read g).trans ((congrArg (sectionPoint f w) recover).trans (section_front _ _ _ hz))⟩
  · rintro ⟨g,rfl⟩
    change g ∘ chartGraphCoordinates D ![r,u] ∈ _
    rw [read]
    exact section_mem _ _ _ _ (inside g)

/-- A nonzero denominator supplies a point on the open and the graph
comparison computes the public rank on a single compactification in all degrees. -/
theorem scalarPrincipal_publicRanks (nz : D ≠ 0) [IsDomain (Localization.Away D)] {m b : ℕ}
    (A : Phase k m n) (size : A.bounded b) (z : Vec (Alg k) m)
    (dom : ∀ x, x ∈ A.domain z ↔ eval x D ≠ 0) (phase : ∀ x ∈ A.domain z, eval x D * A.value z x = eval x N)
    (unit : ∀ x ∈ A.domain z, A.unit z x = eval x U) (et : Algebra.Etale (S) (Cover (u))) (odd : ringChar k ≠ 2)
    (ψ : AddChar k ℂ) :
    ∃ C : TauCeti.Compactification (Spec.algebraMap (K) (S)), ∀ q,
      referenceEtale.rank A ψ z q = compactTowerRank C.j (signedTower (k:=k) (r) (u) et) geometricCoefficientEmbedding ψ q := by
  obtain ⟨g,non⟩ := TauCeti.exists_algHom_apply_ne_zero_of_ne_zero (k:=K) («K»:=K) nz
  let x (i : Fin n) := g (X i)
  have evalEq : aeval x = g := MvPolynomial.algHom_ext fun i ↦ aeval_X _ _
  have point : x ∈ A.domain z := (dom _).mpr (by rwa [←aeval_eq_eval,evalEq])
  exact referenceRank_onRegularGraph D (r) (u) A size z ⟨x,point⟩ (scalarPrincipal_graph D N U dom phase unit) et odd ψ

variable (P : Pencil (Alg k) 6) (ν : Vec (Alg k) 6) (l : Vec (Alg k) 2)
local notation "d₀" => (pencilPolynomial P).det
local notation "n₀" => pencilNumerator P ν l
local notation "pencil" => determinantPencilFibre (k:=k) P ν l

/-- Boundedness of the actual unpulled dilation of the pencil on D≠0. -/
theorem determinantDilation_bounded : ∃ b, (dilation (pencil)).bounded b := by
  obtain ⟨b,base⟩ := boundedChartFraction (pencil) (d₀) 0 (n₀) (d₀)
    (fun x ↦ by simp only [map_zero,and_true]; rfl) (fun _ _ ↦ rfl) (fun _ hx ↦ hx)
    (fun x hx ↦ (mul_comm ..).trans (((determinantPencil_originalGraph P ν l).2.2 x hx _).mp rfl))
  obtain ⟨B,all⟩ := ScalarDilation.dilation_bounded b
  exact ⟨B,all k 2 (pencil) base⟩

/-- Every nonzero scalar uses the public rank of the original determinant
dilation with its true numerator, determinant unit and arbitrary character. -/
theorem determinantDilation_scalarRanks (nz : (pencilPolynomial P).det ≠ 0)
    [IsDomain (Localization.Away (pencilPolynomial P).det)] (v : (Alg k)ˣ) (odd : ringChar k ≠ 2) (ψ : AddChar k ℂ) :
    let S₁ := Localization.Away (d₀)
    let d := algebraMap (Poly (K) 2) S₁ (d₀)
    ∃ (L : TauCeti.Compactification (Spec.algebraMap (K) S₁)) (et : Algebra.Etale S₁ (Cover d)), ∀ q,
      referenceEtale.rank (dilation (pencil)) ψ ![(v:K)] q =
        compactTowerRank L.j (signedTower (k:=k) (chartFraction (d₀) (C (v:K) * (n₀))) d et) geometricCoefficientEmbedding ψ q := by
  let S₁ := Localization.Away (d₀)
  let d := algebraMap (Poly (K) 2) S₁ (d₀)
  have two : IsUnit (2:S₁) := by simpa only [map_ofNat] using (Deligne.geometricTwo_neZero odd).out.isUnit.map (algebraMap (K) S₁)
  let et := (cover_finiteEtale d (IsLocalization.Away.algebraMap_isUnit (d₀)) two).1
  obtain ⟨b,size⟩ := determinantDilation_bounded P ν l
  have eq (x) (hx : x ∈ (dilation (pencil)).domain ![(v:K)]) :
      eval x (d₀) * (dilation (pencil)).value ![(v:K)] x = eval x (C (v:K) * (n₀)) := by
    rw [map_mul,eval_C]
    change eval x (d₀) * ((v:K) * pencilPhase P ν l x) = _
    rw [mul_left_comm]
    exact congrArg ((v:K)*·) (((determinantPencil_originalGraph P ν l).2.2 x hx _).mp rfl)
  obtain ⟨L,ranks⟩ := scalarPrincipal_publicRanks (d₀) (C (v:K) * (n₀)) (d₀) nz (dilation (pencil))
    size ![(v:K)] (fun _ ↦ Iff.rfl) eq (fun _ _ ↦ rfl) et odd ψ
  exact ⟨L,et,ranks⟩

end DimensionGrowth.RatioLeray
