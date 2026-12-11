/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalPhysicalRows
import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalEndpointDivisor

/-! The physical rows of the seven-variable tangent pencil use the
original hyperplane at the endpoints and a polynomial at the centre. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.Pencil
open MovingEightPair MovingRadical RegularRadical MaskedRay

theorem sevenPencil_polynomialCentreRows (projection : Claim.projectScalarStrata) (K : ℝ) (nonneg : 0≤K) :
    ∃ A b p : ℕ,∀ (k : Type) [Field k] [Fintype k],p<ringChar k →
      ∀ (F : Poly k 9),F.IsHomogeneous 3 →
      ∀ (d : ℕ) (D : Poly k 2),0<d → d≤9 → D.IsHomogeneous d → D≠0 →
      ∀ (ψ : AddChar k ℂ),ψ≠1 →
      (∀ (h w : Vec k 9) (s : Vec k 2),
        ‖genericPairTerm ψ F (fun t ↦ t 0≠0) (fun t ↦ eval t D≠0) h w s‖≤K*residueSize k^(5:ℝ)) →
      fitsFifth (n:=9) (fun z ↦ if front z=0 then 0 else
        genericPart ψ F (fun t ↦ t 0≠0) (fun t ↦ eval t D≠0) (front z) (back z)) A b := by
  obtain ⟨b,A,p,table⟩ := selectedPhysicalRowsOn projection 7 12 10 (by decide) (by decide) K nonneg
    (by norm_num) (by norm_num)
  refine ⟨A,b,p,?_⟩
  intro k _ _ char F hom d D pos cap form nonzero ψ nt bound
  let Y : Poly k 2 := X 0
  have hy : Y.IsHomogeneous 1 := isHomogeneous_X k _
  let M := EndpointOpen.ofForm Y hy (by decide : 0<1)
  let V := EndpointOpen.ofForm D form pos
  let O := {t | eval t (geometric Y)≠0}
  let U := {t | eval t (geometric D)≠0}
  obtain ⟨H,cx,W,mem,len,planes,cut,stable⟩ := polynomialOpen (by decide : 0<1) Y hy (X_ne_zero _)
  obtain ⟨J,cU,W',mem',len',planes',cut',stable'⟩ := polynomialOpen pos D form nonzero
  have adm : admissibleOpen H O 12 := ⟨cx.enlarge (by decide),W,mem,by omega,planes,cut,stable⟩
  have admU : admissibleOpen J U 12 := ⟨cU.enlarge (by omega),W',mem',by omega,planes',cut',stable'⟩
  have grid (E : Poly k 2) (t : Vec k 2) : geomGrid {v | eval v (geometric E)≠0} t ↔ eval t E≠0 := by
    change eval ((algebraMap k (Alg k)) ∘ t) (map _ E)≠0 ↔ _
    rw [←MvPolynomial.map_eval,map_ne_zero_iff _ (algebraMap k (Alg k)).injective]
  have mask : M.test=(fun t ↦ t 0≠0) := by
    funext t
    apply propext
    change eval t (X 0)≠0 ↔ _
    rw [eval_X]
  have centre : V.test=(fun t ↦ eval t D≠0) := rfl
  let T (z : Vec k (9+9)) := genericPairTerm ψ F M.test V.test (front z) (back z)
  have est := table k char F hom M V H J O U adm admU (grid Y) (grid D) ψ nt T
    (fun _ _ _ ↦ rfl) (fun z s ↦ by
      change ‖genericPairTerm ψ F M.test V.test (front z) (back z) s‖≤_
      simpa only [mask,centre,show ((10:ℕ):ℝ)/2=5 by norm_num] using bound (front z) (back z) s)
  apply est.of_norm_le
  intro z
  simp only [genericPart_eq_average,T,mask,centre,le_refl]

end DimensionGrowth.Pencil
