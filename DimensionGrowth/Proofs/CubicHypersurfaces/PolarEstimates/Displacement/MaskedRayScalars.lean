/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedRayPartition
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayScalarTransform
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreScalarChange

/-! At a fixed deleted direction, retain the three nonzero scalar tests and
both original endpoint opens when changing to the scale U and ratio r. -/
@[expose] public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
open DimensionGrowth.Pencil
open DimensionGrowth.MovingEightPair
namespace DimensionGrowth.MaskedRay
variable {k : Type} [Field k] [Fintype k] {N : ℕ}

def rayEnds (M : EndpointOpen k) (p : Vec k 2) (r : k) (v : Vec k 2) : Prop :=
  M.test (v-r • p) ∧ M.test (v+(1-r) • p)

def fixedDeletedRay (ψ : AddChar k ℂ) (F : Poly k (N+2)) (M : EndpointOpen k) (q : Vec k 2)
    (h w : Vec k (N+2)) (u : k) : ℂ :=
  let f := w+u • gradientAt F h
  let p := back (m:=N) h
  ∑ r : k,∑ t : k,if r≠0 ∧ r≠1 ∧ t≠0 ∧ rayEnds M p r (t • q) then
    ψ (u*(1-2*r)*eval h F-r*dot w h)*rayTangentSum ψ F q (u/(r*(1-r))) t (front f) (back f) else 0

private theorem fixedRatio [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ)
    {F : Poly k (N+2)} (hom : F.IsHomogeneous 3) (M : EndpointOpen k) (γ : Point k 2)
    (h w : Vec k (N+2)) {u r : k} (nu : u≠0) (nr : r≠0) (no : r≠1) :
    let a := u/r
    let b := u/(1-r)
    let f := w+u • gradientAt F h
    phaseSum ψ {x | appendMask M.mask h x ∧ onRay γ (back (m:=N) (x+(b/(a+b)) • h))}
      (fun x ↦ a*eval x F+b*eval (x+h) F+dot w x) =
      ∑ t : k,if t≠0 ∧ rayEnds M (back h) r (t • γ.rep) then
        ψ (u*(1-2*r)*eval h F-r*dot w h)*rayTangentSum ψ F γ.rep (u/(r*(1-r))) t (front f) (back f) else 0 := by
  intro a b f
  obtain ⟨_,_,ratio⟩ := quadricZeroCentre_scalar_inverse u r nu nr no
  change b/(a+b)=r at ratio
  have den : a+b≠0 := by dsimp [a,b];field_simp [nr,sub_ne_zero.mpr no.symm];simpa using nu
  have scale : (a+b)*r*(1-r)=u := by dsimp [a,b];field_simp [nr,sub_ne_zero.mpr no.symm];ring
  have sig : a+b=u/(r*(1-r)) := (eq_div_iff (mul_ne_zero nr (sub_ne_zero.mpr no.symm))).mpr (by rwa [←mul_assoc])
  rw [EndpointOpen.mask,normalCentre_fixedPair ψ hom (M.test) (onRay γ) h w a b den,ratio,scale,mul_sum]
  let g (v : Vec k 2) := if rayEnds M (back h) r v then
    ψ (u*(1-2*r)*eval h F-r*dot w h)*rayTangentSum ψ F v (a+b) 1 (front f) (back f) else 0
  have ray (v : Vec k 2) : onRay γ v ↔ ∃ s : k,s≠0 ∧ s • γ.rep=v := by
    rw [onRay,γ.submodule_eq,Submodule.mem_span_singleton]
    constructor
    · rintro ⟨nv,s,eq⟩;exact ⟨s,fun ns ↦ nv (eq ▸ (by rw [ns,zero_smul])),eq⟩
    · rintro ⟨s,ns,eq⟩;exact ⟨eq ▸ smul_ne_zero ns γ.rep_ne_zero,s,eq⟩
  trans ∑ v : Vec k 2,if ∃ s : k,s≠0 ∧ s • γ.rep=v then g v else 0
  · apply sum_congr rfl;intro v _
    by_cases on : onRay γ v <;> by_cases keep : rayEnds M (back h) r v
    all_goals simp only [←ray,on,rayEnds] at *
    all_goals simp [g,rayEnds,keep,f]
  rw [raySum γ.rep γ.rep_ne_zero]
  apply sum_congr rfl;intro t _
  by_cases nz : t≠0 <;> by_cases keep : rayEnds M (back h) r (t • γ.rep)
  all_goals simp [g,nz,keep,sig,rayTangentSum]

theorem deletedOneRay_eq_fixed [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (F : Poly k (N+2))
    (hom : F.IsHomogeneous 3) (M : EndpointOpen k) (γ : Point k 2) (h w : Vec k (N+2)) :
    deletedOneRay ψ F M γ h w=(Fintype.card k:ℂ)⁻¹^2 * ∑ u : k,if u=0 then 0 else fixedDeletedRay ψ F M γ.rep h w u := by
  let slice (a b : k) := phaseSum ψ {x | appendMask M.mask h x ∧ onRay γ (back (m:=N) (x+(b/(a+b)) • h))}
    (fun x ↦ a*eval x F+b*eval (x+h) F+dot w x)
  have orig (a b : k) : phaseSum ψ {x | appendMask M.mask h x ∧ a*b*(a+b)≠0 ∧ onRay γ (back (m:=N) (x+(b/(a+b)) • h))}
      (fun x ↦ a*eval x F+b*eval (x+h) F+dot w x)=if a*b*(a+b)≠0 then slice a b else 0 := by
    by_cases good : a*b*(a+b)≠0 <;> simp [phaseSum,slice,good]
  unfold deletedOneRay scalarPiece
  apply congrArg (_*·)
  trans ∑ a : k,∑ b : k,if a*b*(a+b)≠0 then slice a b else 0
  · exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ orig a b
  have changeVars := quadricZeroCentre_scalarChangeOn (fun _ : k ↦ True) slice
  simp only [and_true] at changeVars
  rw [changeVars,sum_filter]
  apply sum_congr rfl;intro u _
  by_cases nu : u=0
  · simp [nu]
  rw [ite_eq_left nu,ite_eq_right nu,quadricZeroCentreRatios,sum_filter,fixedDeletedRay]
  apply sum_congr rfl;intro r _
  by_cases rat : r≠0 ∧ r≠1
  · rw [ite_eq_left rat]
    have condition (T : Prop) : (r≠0 ∧ r≠1 ∧ T) ↔ T := ⟨fun e ↦ e.2.2,fun e ↦ ⟨rat.1,rat.2,e⟩⟩
    simp_rw [condition]
    exact fixedRatio ψ hom M γ h w nu rat.1 rat.2
  · rw [ite_eq_right rat];symm
    exact sum_eq_zero fun t _ ↦ ite_eq_right (fun hit ↦ rat ⟨hit.1,hit.2.1⟩)

end DimensionGrowth.MaskedRay
