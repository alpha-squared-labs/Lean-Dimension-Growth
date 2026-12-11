/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.DeterminantCharts.RatioDeterminantGraphClosure
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioCurveLiftingCoordinates
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularTernaryCentreGraph

/-! Recover the whole determinant-open pencil algebra from the reduced
six-coordinate graph by inverting the single original mask. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.RatioLeray
open RatioChart BettiPhaseGraph FourierConstructibleCurve
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 180000
attribute [local irreducible] pencilPolynomial pencilNumerator pencilPhase

def determinantGraphMask (K : Type) [Field K] : Poly K 6 := (X 2*(1-X 2))*X 5

variable {k : Type} [Field k] (P : Pencil (Alg k) 6) (ν : Vec (Alg k) 6) (l : Vec (Alg k) 2) (U κ : Alg k) (nz : U ≠ 0) (c : Bool) (odd : (2:Alg k) ≠ 0)
local notation "Ω" => Alg k
local notation "S₀" => ratioTorusSource U c
local notation "d₁" => MvPolynomial.map (algebraMap (Alg k) (S₀)) (pencilPolynomial P).det
local notation "B₁" => Localization.Away (d₁)
local notation "j₁" => algebraMap (Poly (S₀) 2) (B₁)
local notation "orig" => ratioPullback (dilation (determinantPencilFibre (k:=k) P ν l)) U κ c
local notation "G" => graph ((orig).domain 0) ((orig).value 0) ((orig).unit 0)
local notation "coords" => determinantGraphCoordinates P ν l U κ c
local notation "I₀" => vanishingIdeal (Alg k) (G)
local notation "q₀" => Ideal.Quotient.mk (I₀)
local notation "m₀" => (q₀) (determinantGraphMask (Alg k))
local notation "A₀" => (Poly (Alg k) 6 ⧸ (I₀))
local notation "L₀" => Localization.Away (m₀)
local notation "loc" => algebraMap (A₀) (L₀)

include nz in
theorem determinantGraphMask_unit : IsUnit (aeval (coords) (determinantGraphMask Ω)) := by
  simp only [determinantGraphMask,map_mul,map_sub,map_one,aeval_X]
  let t := algebraMap (S₀) (B₁)
  change IsUnit ((t (rho U c)*(1-t (rho U c)))* (j₁) (d₁))
  have ru := ((rhoFactors U nz c).1.mul (rhoFactors U nz c).2).map t
  rw [map_mul,map_sub,map_one] at ru
  exact ru.mul (IsLocalization.Away.algebraMap_isUnit (d₁))

include nz odd in
/-- Over both original ratio curves, including when the determinant open
is empty, the localized reduced graph equals the complete Cartesian source
algebra. Every original coordinate polynomial is sent to its evaluation. -/
theorem determinantGraph_localization :
    ∃ e : (L₀) ≃ₐ[Ω] (B₁), ∀ F : Poly Ω 6, e ((loc) ((q₀) F)) = aeval (coords) F := by
  let ev := aeval (R:=Ω) (coords)
  have ker := determinantGraph_vanishingIdeal P ν l U κ nz c odd
  let q : (A₀) →ₐ[Ω] (B₁) := Ideal.Quotient.liftₐ (I₀) ev (fun F h ↦ by rw [ker] at h; exact h)
  have qinj : Function.Injective q := by
    apply (injective_iff_map_eq_zero q).mpr
    intro b eq
    obtain ⟨F,rfl⟩ := Ideal.Quotient.mk_surjective b
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [ker]
    exact eq
  have unit : IsUnit (q (m₀)) := determinantGraphMask_unit P ν l U κ nz c
  let f := IsLocalization.Away.liftAlgHom (m₀) (f:=q) unit (S:=L₀)
  have fq (b : A₀) : f ((loc) b) = q b := IsLocalization.Away.lift_eq (m₀) unit b
  have inj : Function.Injective f := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (m₀)) f.toRingHom).mpr
    intro a b
    exact ⟨congrArg f,fun h ↦ congrArg (loc) (qinj ((fq a).symm.trans (h.trans (fq b))))⟩
  let x (i : Fin 6) := (loc) ((q₀) (X i))
  have fx (i : Fin 6) : f (x i) = (coords) i := (fq ((q₀) (X i))).trans (aeval_X ..)
  have un : IsUnit ((x 2*(1-x 2))*x 5) := by
    have h : IsUnit ((loc) (m₀)) := IsLocalization.Away.algebraMap_isUnit (m₀)
    let incl := (loc).comp (q₀)
    change IsUnit (incl ((X 2*(1-X 2))*X 5)) at h
    rw [map_mul,map_mul,map_sub,map_one] at h
    exact h
  let s := IsScalarTower.toAlgHom Ω (S₀) (B₁)
  obtain ⟨g,fg⟩ := liftRatioCoordinates U nz c f inj s (x 2) (x 3) (fx 2)
    (fun hc ↦ by subst c; exact fx 3) (IsUnit.mul_iff.mp un).1
  let h := aevalTower g (fun i : Fin 2 ↦ x i.castSucc.castSucc.castSucc.castSucc)
  have fh : f.comp h = IsScalarTower.toAlgHom Ω (Poly (S₀) 2) (B₁) := by
    apply AlgHom.toRingHom_injective
    apply MvPolynomial.ringHom_ext
    · intro a
      change f (h (C a)) = (j₁) (C a)
      rw [show h (C a) = g a from aevalTower_C ..]
      have eq := DFunLike.congr_fun fg a
      change f (g a) = algebraMap (S₀) (B₁) a at eq
      rw [eq,IsScalarTower.algebraMap_apply (S₀) (Poly (S₀) 2) (B₁),MvPolynomial.algebraMap_eq]
    · intro i
      change f (h (X i)) = (j₁) (X i)
      rw [show h (X i) = x i.castSucc.castSucc.castSucc.castSucc from aevalTower_X ..,fx]
      fin_cases i <;> rfl
  have den : h (d₁) = x 5 := inj ((DFunLike.congr_fun fh (d₁)).trans (fx 5).symm)
  have invert : IsUnit (h (d₁)) := den ▸ (IsUnit.mul_iff.mp un).2
  let lift := IsLocalization.Away.liftAlgHom (d₁) (f:=h) invert (S:=B₁)
  have eq : f.comp lift = AlgHom.id Ω (B₁) := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (d₁))
    apply RingHom.ext
    intro a
    change f (lift ((j₁) a)) = (j₁) a
    rw [show lift ((j₁) a) = h a from IsLocalization.Away.lift_eq (d₁) invert a]
    exact DFunLike.congr_fun fh a
  let e := AlgEquiv.ofBijective f ⟨inj,fun y ↦ ⟨lift y,DFunLike.congr_fun eq y⟩⟩
  exact ⟨e,fun F ↦ fq ((q₀) F)⟩

include nz odd in
/-- The original graph is precisely the principal open of its own reduced
closure cut out by the same mask. -/
theorem determinantGraph_principal (z : zeroLocus Ω (I₀)) :
    z.val ∈ (G) ↔ eval z.val (determinantGraphMask Ω) ≠ 0 := by
  refine (Set.ext_iff.mp (determinantGraph_points P ν l U κ nz c) z.val).trans ?_
  constructor
  · rintro ⟨h,eq⟩
    rw [←eq]
    have ev (F : Poly Ω 6) : h (aeval (coords) F) = eval (h ∘ (coords)) F := by
      rw [←AlgHom.comp_apply,comp_aeval,aeval_eq_eval];rfl
    exact (ev _ ▸ ((determinantGraphMask_unit P ν l U κ nz c).map h).ne_zero)
  · intro hn
    let v := evaluation (G) z
    let h := IsLocalization.Away.liftAlgHom (m₀) (f:=v) (isUnit_iff_ne_zero.mpr hn) (S:=L₀)
    obtain ⟨e,coord⟩ := determinantGraph_localization P ν l U κ nz c odd
    refine ⟨h.comp e.symm.toAlgHom,funext fun i ↦ ?_⟩
    change h (e.symm ((coords) i)) = z.val i
    rw [←show e ((loc) ((q₀) (X i))) = (coords) i from (coord _).trans (aeval_X ..),e.symm_apply_apply]
    exact (IsLocalization.Away.lift_eq (m₀) (show IsUnit (v (m₀)) from isUnit_iff_ne_zero.mpr hn) ((q₀) (X i))).trans (eval_X ..)

end DimensionGrowth.RatioLeray
