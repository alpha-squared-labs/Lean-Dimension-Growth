/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptCurvePoints
public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptCartesian

/-! The prime-open pencil model over either ratio curve has exactly the
original four-coordinate points, with the original phase and determinant. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.RatioLeray
open RatioChart
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {n : ℕ}
variable (D : Poly K n)
local notation "d" => MvPolynomial.map (algebraMap K A) D
local notation "B" => Localization.Away (d)
local notation "j" => algebraMap (Poly A n) (B)

theorem spatialEval_baseChange (h : A →ₐ[K] K) (x : Vec K n) (P : Poly K n) :
    aevalTower h x (MvPolynomial.map (algebraMap K A) P) = eval x P := by
  change eval₂Hom h.toRingHom x (MvPolynomial.map (algebraMap K A) P) = _
  rw [eval₂Hom_map_hom]
  have eq : h.toRingHom.comp (algebraMap K A) = RingHom.id K := RingHom.ext h.commutes
  rw [eq]
  rfl

/-- A field point of the principal spatial open over a fixed base ring. -/
def pencilPointMap (h : A →ₐ[K] K) (x : Vec K n) (hx : eval x D ≠ 0) : (B) →ₐ[K] K :=
  IsLocalization.Away.liftAlgHom (d) ((spatialEval_baseChange h x D).symm ▸ isUnit_iff_ne_zero.mpr hx)

theorem pencilPointMap_mk (h : A →ₐ[K] K) (x : Vec K n) (hx : eval x D ≠ 0) (Q : Poly A n) :
    pencilPointMap D h x hx ((j) Q) = aevalTower h x Q :=
  IsLocalization.Away.lift_eq (d) ((spatialEval_baseChange h x D).symm ▸ isUnit_iff_ne_zero.mpr hx) Q

/-- The full regular fraction on the principal determinant chart, evaluated
in the given spatial and ratio coordinates. -/
theorem pencilPointMap_fraction (h : A →ₐ[K] K) (x : Vec K n) (hx : eval x D ≠ 0) (N : Poly A n) :
    pencilPointMap D h x hx (chartFraction (d) N) = (aevalTower h x N)/(eval x D) := by
  let f := pencilPointMap D h x hx
  have den : f ((j) (d)) = eval x D := (pencilPointMap_mk D h x hx _).trans (spatialEval_baseChange h x D)
  apply (eq_div_iff hx).mpr
  change f _ * eval x D = _
  rw [←den,←map_mul,mul_comm,chartFraction_equation,pencilPointMap_mk]

/-- An arbitrary field point of the ratio pencil chart is uniquely
specified by its base point and spatial coordinates with nonzero denominator. -/
def pencilPointEquiv : ((B) →ₐ[K] K) ≃ ((A →ₐ[K] K) × {x : Vec K n // eval x D ≠ 0}) := by
  let base (f : (B) →ₐ[K] K) := f.comp (IsScalarTower.toAlgHom K A (B))
  let spatial (f : (B) →ₐ[K] K) (i : Fin n) := f ((j) (X i))
  have rep (f : (B) →ₐ[K] K) (Q : Poly A n) : f ((j) Q) = aevalTower (base f) (spatial f) Q := by
    have eq : f.comp (IsScalarTower.toAlgHom K (Poly A n) (B)) = aevalTower (base f) (spatial f) := by
      apply AlgHom.toRingHom_injective
      apply MvPolynomial.ringHom_ext
      · intro a
        change f ((j) (C a)) = aevalTower (base f) (spatial f) (C a)
        rw [aevalTower_C]
        rw [show (base f) a = f (algebraMap A (B) a) from rfl,IsScalarTower.algebraMap_apply A (Poly A n) (B),MvPolynomial.algebraMap_eq]
      · intro i
        change spatial f i = (aevalTower (base f) (spatial f)) (X i)
        rw [aevalTower_X]
    exact DFunLike.congr_fun eq Q
  have non (f : (B) →ₐ[K] K) : eval (spatial f) D ≠ 0 := by
    have u : IsUnit ((j) (d)) := IsLocalization.Away.algebraMap_isUnit (d)
    rw [←spatialEval_baseChange (base f) (spatial f) D,←rep]
    exact (u.map f).ne_zero
  refine ⟨fun f ↦ (base f,⟨spatial f,non f⟩),fun p ↦ pencilPointMap D p.1 p.2.val p.2.property,?_,?_⟩
  · intro f
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (d))
    exact RingHom.ext (fun Q ↦ (pencilPointMap_mk D (base f) (spatial f) (non f) Q).trans (rep f Q).symm)
  · rintro ⟨h,x,hx⟩
    apply Prod.ext
    · apply AlgHom.ext
      intro a
      change pencilPointMap D h x hx (algebraMap A (B) a) = h a
      rw [IsScalarTower.algebraMap_apply A (Poly A n) (B),MvPolynomial.algebraMap_eq,pencilPointMap_mk,aevalTower_C]
    · apply Subtype.ext
      funext i
      exact (pencilPointMap_mk D h x hx (X i)).trans (aevalTower_X ..)

section DeterminantRatioPoints
variable {k : Type} [Field k] (P : Pencil (Alg k) 6) (ν : Vec (Alg k) 6) (l : Vec (Alg k) 2) (U κ : Alg k) (nz : U ≠ 0) (c : Bool)
local notation "Ω" => Alg k
local notation "S₀" => ratioTorusSource U c
local notation "D₀" => (pencilPolynomial P).det
local notation "N₀" => pencilNumerator P ν l
local notation "d₁" => MvPolynomial.map (algebraMap (Alg k) (S₀)) (D₀)
local notation "B₁" => Localization.Away (d₁)
local notation "j₁" => algebraMap (Poly (S₀) 2) (B₁)
local notation "orig" => ratioPullback (dilation (determinantPencilFibre (k:=k) P ν l)) U κ c
local notation "plane" => {x : Vec (Alg k) 2 // eval x (D₀) ≠ 0}

/-- Decompose a product of the two spatial coordinates and the two stored
ratio coordinates, with an arbitrary spatial mask. -/
def spatialCurvePointEquiv (W : Set (Vec Ω 2)) : (manuscriptCurvePoints U c × W) ≃
    {z : Vec Ω 4 // z 2*(1-z 2) ≠ 0 ∧ (if c then U*(z 3)^2=z 2*(1-z 2) else z 3=0) ∧ front (m:=2) (n:=2) z ∈ W} := by
  let coord (p : manuscriptCurvePoints U c × W) : Vec Ω 4 := ![p.2.val 0,p.2.val 1,p.1.val.1,p.1.val.2]
  have frontEq (p : manuscriptCurvePoints U c × W) : front (m:=2) (n:=2) (coord p) = p.2.val := by
    funext i; fin_cases i <;> rfl
  refine ⟨fun p ↦ ⟨coord p,p.1.property.1,p.1.property.2,(frontEq p).symm ▸ p.2.property⟩,
    fun z ↦ (⟨(z.val 2,z.val 3),z.property.1,z.property.2.1⟩,⟨front (m:=2) (n:=2) z.val,z.property.2.2⟩),?_,?_⟩
  · intro p
    apply Prod.ext
    · exact Subtype.ext rfl
    · exact Subtype.ext (frontEq p)
  · intro z
    apply Subtype.ext
    funext i; fin_cases i <;> rfl

attribute [local irreducible] pencilPolynomial pencilNumerator pencilPhase

/-- The product in the original four coordinates is the determinant
pencil's actual ratio source. -/
def pencilSourcePointEquiv : (manuscriptCurvePoints U c × (plane)) ≃ ((orig).domain 0) :=
  spatialCurvePointEquiv U c {x | eval x (D₀) ≠ 0}

/-- In the original four coordinates this is a bijection between the
geometric points of the Cartesian determinant chart and the exact public
`ratioPullback` domain for each choice of chart. -/
def determinantRatioPointEquiv : ((B₁) →ₐ[Ω] Ω) ≃ ((orig).domain 0) :=
  (pencilPointEquiv (D₀)).trans ((Equiv.prodCongr (manuscriptCurveEquiv U nz c) (Equiv.refl (plane))).trans
    (pencilSourcePointEquiv P ν l U κ c))

local notation "val₁" => chartFraction (d₁) (C (lambda U c : S₀) * MvPolynomial.map (algebraMap (Alg k) (S₀)) (N₀)) +
  (j₁) (C (algebraMap (Alg k) (S₀) (-κ) * rho U c))

theorem pencilPointMap_phase_unit (p : manuscriptCurvePoints U c) (x : Vec Ω 2) (hx : eval x (D₀) ≠ 0) :
    let h := pointToRatioMap U nz c p
    let f := pencilPointMap (D₀) h x hx
    f (val₁) = storedScalar U c p * pencilPhase P ν l x - κ*p.val.1 ∧ f ((j₁) (d₁)) = eval x (D₀) := by
  let h := pointToRatioMap U nz c p
  let f := pencilPointMap (D₀) h x hx
  have t : h (lambda U c : S₀) = storedScalar U c p :=
    congrArg Units.val (fromCoordinates_lambda U c _ _ (pointRelation U nz c p))
  have r : h (rho U c) = p.val.1 := fromCoordinates_rho U c _ _ (pointRelation U nz c p)
  refine ⟨?_,(pencilPointMap_mk (D₀) h x hx _).trans (spatialEval_baseChange h x _)⟩
  have factor : eval x (D₀) * pencilPhase P ν l x = eval x (N₀) :=
    ((determinantPencil_originalGraph (k:=k) P ν l).2.2 x hx _).mp rfl
  change f (val₁) = _
  rw [map_add,pencilPointMap_fraction,pencilPointMap_mk,aevalTower_C,map_mul,aevalTower_C,
    spatialEval_baseChange,map_mul,h.commutes,t,r]
  change (storedScalar U c p * eval x (N₀)) / eval x (D₀) + (-κ)*p.val.1 = _
  rw [←factor]
  field_simp [hx]
  ring

/-- The bijection preserves both coefficients evaluated on every original
geometric point, including the Kummer determinant itself. -/
theorem determinantRatioPoint_phase_unit (z : (orig).domain 0) :
    let f := (determinantRatioPointEquiv P ν l U κ nz c).symm z
    f (val₁) = (orig).value 0 z.val ∧ f ((j₁) (d₁)) = (orig).unit 0 z.val := by
  let p : manuscriptCurvePoints U c := ⟨(z.val 2,z.val 3),z.property.1,z.property.2.1⟩
  let x := front (m:=2) (n:=2) z.val
  have hx : eval x (D₀) ≠ 0 := z.property.2.2
  exact pencilPointMap_phase_unit P ν l U κ nz c p x hx
end DeterminantRatioPoints
end DimensionGrowth.RatioLeray
