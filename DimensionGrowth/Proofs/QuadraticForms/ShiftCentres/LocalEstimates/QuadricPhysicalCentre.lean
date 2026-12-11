/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalMask
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOddRadicalCone
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal
import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilRegularCentre

/-! Translation to the original barycentre of the two scalar phases.
The two translated endpoint tests and the regular-centre condition remain in the sum. -/

public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth

theorem quadricPhysicalPair_centre {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
    {N : ℕ} {F : Poly k (N+3)} (hom : F.IsHomogeneous 3) (ψ : AddChar k ℂ)
    (h w : Vec k (N+3)) (a : Vec k 2) (live : a 0*a 1*(a 0+a 1)≠0) :
    let σ := a 0+a 1
    let ρ := a 1/σ
    let U := σ*ρ*(1-ρ)
    let f := w+U • gradientAt F h
    let p := back (m:=N) (n:=3) h
    quadricPhysicalPair F ψ h w a = ψ (U*(1-2*ρ)*eval h F-ρ*dot w h)*
      ∑ t : Vec k 3,if t 0≠0 ∧ (t 0+ -(ρ*p 0)≠0 ∧ t 0+(1-ρ)*p 0≠0) then
        quadricCentredRay F ψ σ (front (n:=3) f) (back (m:=N) f) t else 0 := by
  intro σ ρ U f p
  have den : σ≠0 := right_ne_zero_of_mul live
  let mask (t : Vec k 3) : Prop := t 0≠0
  let S := {x | mask (back (m:=N) x)}
  have test (x : Vec k (N+3)) :
      (back (m:=N) (n:=3) x 0≠0 ∧ back (m:=N) (n:=3) (x+h) 0≠0 ∧
        quadricCentreCoefficient (back x) p (a 0) (a 1)≠0) ↔
        appendMask S h x ∧ mask (back (x+ρ • h)) := by
    change _ ∧ _ ∧ quadricCentreCoefficient (back x) p (a 0) (a 1)≠0 ↔ (_ ∧ _) ∧ (back x+ρ • p) 0≠0
    rw [and_assoc]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
      not_congr (quadricCentre_coefficient_zero_iff (back x) p (a 0) (a 1) den)
  rw [quadricPhysicalPair,ite_eq_left live,
    show {x | _ ∧ _ ∧ quadricCentreCoefficient (back x) p (a 0) (a 1)≠0}=
      {x | appendMask S h x ∧ mask (back (x+ρ • h))} from Set.ext test,
    Pencil.normalCentre_fixedPair_dimension ψ hom mask mask h w (a 0) (a 1) den]
  congr 1
  apply sum_congr rfl
  intro t _
  simp only [mask,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,sub_eq_add_neg,quadricCentredRay,
    σ,ρ,U,f,p]

theorem quadricCentredRay_vanish_of_incompatible {k : Type} [Field k] [Fintype k] {N : ℕ}
    (F : Poly k (N+3)) (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3) (C : Vec k 3 → k)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (σ : k) (nz : σ≠0)
    (v : Vec k N) (l t : Vec k 3) (reg : t 0≠0)
    (outside : v+σ • quadricZeroCentreOutputs B t∉M.mulVecLin.range) : quadricCentredRay F ψ σ v l t=0 := by
  have live : quadricCentreCoefficient t 0 σ 0≠0 := by
    simpa [quadricCentreCoefficient] using mul_ne_zero nz reg
  have off := (quadricRegularCentre_tangentSum ψ nt odd M sym B C 0 v t 0 l σ 0 live).1
  have dead := off (by simpa [quadricCentreFrequency] using outside)
  simpa only [quadricCentredRay,quadricCentrePhase,model,zero_mul,add_zero] using dead

end DimensionGrowth
