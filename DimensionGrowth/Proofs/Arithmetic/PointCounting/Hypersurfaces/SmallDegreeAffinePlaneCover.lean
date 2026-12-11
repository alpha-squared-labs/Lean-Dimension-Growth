/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.SmallDegreePlaneCover
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.SmoothAffinePlaneClass
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates
import Mathlib.Tactic

/-! On the first integral chart, the high-multiplicity points are
handled by the same global section as in projective height. The
smooth-class prime norm uses the affine exponent 1/δ. -/

public noncomputable section
open Module MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

/-- For each fixed number field, a curve of degree 2≤δ≤3(1+log B)
in the original affine integral box is covered by proper homogeneous
sections of total degree O_K(δ B^(1/δ) (1+log B)^9). -/
theorem smallDegreeAffinePlane_coverCost (K : Type) [Field K] [NumberField K] :
    ∃ C≥(1:ℝ), ∀ {δ : ℕ} (F : Poly K 3) (B : ℝ), F.IsHomogeneous δ → Irreducible F →
      2≤δ → 2≤B → let L := 1+Real.log B; (δ:ℝ)≤3*L →
      ∃ (r : ℕ) (T : Finset (Poly K 3)), 0<r ∧
        (T.card:ℝ)*r≤C*δ*B^(1/(δ:ℝ))*L^9 ∧ (∀ H∈T, H.IsHomogeneous r ∧ ¬F∣H) ∧
        ∀ y∈integralBox K 2 B, eval (Fin.cons 1 y) F=0 → ∃ H∈T, eval (Fin.cons 1 y) H=0 := by
  obtain ⟨C,one,all⟩ := smallDegreePlane_coverCostOfSmoothClasses K 1 zero_le_one
    (fun B ↦ firstIntegralChart B) (by
      intro A aOne
      obtain ⟨D,dOne,budget⟩ := smoothAffinePlane_hilbertPrimeBudget K
      refine ⟨D,dOne,?_⟩
      intro δ u F B model hom irr dtwo du btwo size P maximal np content prime
      letI := maximal
      letI := Ideal.Quotient.field P
      let S := model.lowPoints B P maximal 2 ∩ firstIntegralChart B
      have classCut := smoothPlane_primeEquationsOn (r:=δ+u+1) model hom P maximal np content S
        (fun p hp ↦ hp.1) (by
          intro b smooth T inside repr
          apply smoothAffinePlane_hilbertClassEquation model hom irr dtwo (by omega) (by linarith)
            (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
            b.rep b.rep_ne_zero smooth T (fun p hp ↦ (inside p hp).1.1.1) (fun p hp ↦ (inside p hp).2) repr
          rw [Ideal.mk_ker]
          exact budget (u:=u+1) dtwo (by omega) btwo (by push_cast; linarith) prime)
      obtain ⟨cuts,num,proper,cover⟩ := classCut
      exact ⟨cuts,num,proper,fun p low inside ↦ cover p ⟨low,inside⟩⟩)
  refine ⟨C,one,?_⟩
  intro δ F B hom irr two bTwo L small
  obtain ⟨r,T,pos,cost,forms,cover⟩ := all F B hom irr two bTwo small
  refine ⟨r,T,pos,cost,forms,?_⟩
  intro y box on
  let z : Vec K 3 := Fin.cons 1 y
  have nz : z≠0 := fun zero ↦ (one_ne_zero : (1:K)≠0) (congrFun zero 0)
  let p := Projectivization.mk K z nz
  obtain ⟨a,rep⟩ := Projectivization.exists_smul_eq_mk_rep K z nz
  have coord : p.rep=(a:K) • z := rep.symm
  have nonzero : p.rep 0≠0 := by rw [coord]; exact mul_ne_zero a.ne_zero one_ne_zero
  have normalized : firstChartCoordinates p.rep=y := by
    rw [coord,firstChartCoordinates_smul _ a.ne_zero]
    simp only [firstChartCoordinates,z,Fin.cons_zero,inv_one,one_smul,Fin.tail_cons]
  have onEq {t : ℕ} (H : Poly K 3) (deg : H.IsHomogeneous t) : p∈hypersurface H ↔ eval z H=0 := by
    change eval p.rep H=0 ↔ _
    rw [coord,deg.eval_smul,mul_eq_zero,or_iff_right (pow_ne_zero _ a.ne_zero)]
  have bOne : 1≤B := by linarith
  have height : p.mulHeight≤B := by
    change (Projectivization.mk K z nz).mulHeight≤B
    rw [Projectivization.mulHeight_mk]
    apply height_of_integralWidth _ bOne
    intro j
    cases j using Fin.cases with
    | zero => simpa [z,integralWidth] using (show IsIntegral ℤ (1:K) ∧ 1≤B from ⟨isIntegral_one,bOne⟩)
    | succ i => exact ⟨box.1 i,box.2 i⟩
  obtain ⟨H,mem,cut⟩ := cover p ⟨(onEq F hom).mpr on,height⟩
    (show p∈firstIntegralChart B from ⟨nonzero,normalized ▸ box⟩)
  exact ⟨H,mem,(onEq H (forms H mem).1).mp cut⟩

end DimensionGrowth
