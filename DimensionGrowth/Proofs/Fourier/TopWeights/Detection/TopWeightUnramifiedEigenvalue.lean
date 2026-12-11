/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightConstantFrobenius
public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurvePureBlockSystems
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-! A Frobenius eigenline gives an unramified scalar character over the
coefficient field containing the eigenvalue. Its values at all closed
points are the corresponding powers of the prescribed eigenvalue. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Matrix
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] {X : Scheme.{0}} [ConnectedSpace X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : GeometricPoint X)
    (p n : ℕ) [Fact p.Prime] [CharP k p] (card : Fintype.card k = p^n)
    {E : Type} [Field E] [Algebra ℚ_[2] E] {l r : ℕ} (b : Module.Basis (Fin l) ℚ_[2] E)
    (ρ : EtaleFundamentalGroup X x →* GL (Fin r) E) (cρ : Continuous (restrictScalarsRep b ρ))
local notation "Γ" => EtaleFundamentalGroup X x
local notation "Fr" y:arg => geometricFrobeniusFamily f x (y)

include card cρ in
/-- A continuous coefficient representation makes every split eigenvalue
of any one monodromy element an admissible unramified value. -/
theorem unramifiedCharacter_of_matrixEigenvalue (g₀ : Γ) (v₀ : E)
    (root : (ρ g₀).val.charpoly.IsRoot v₀) :
    ∃ χ : Γ →* Eˣ, (let := leftMulMatrixTopology b; Continuous χ) ∧
      (∀ g ∈ (etaleFundamentalGroupMap f x).toMonoidHom.ker, χ g = 1) ∧
      ∀ y : closedPoints X, (χ (Fr y) : E) = v₀ ^ residueDegree f y.val := by
  classical
  let := leftMulMatrixTopology b
  let := isTopologicalRing_leftMulMatrixTopology b
  have : T2Space E := (show Topology.IsEmbedding (Algebra.leftMulMatrix b) from
    ⟨isInducing_leftMulMatrix b,Algebra.leftMulMatrix_injective b⟩).t2Space
  have := compactSpace_etaleFundamentalGroup X x
  have := t2Space_etaleFundamentalGroup X x
  have cont := (continuous_iff_continuous_restrictScalarsRep b ρ).mpr cρ
  let M (g : Γ) := (ρ g).val.mulVecLin
  have comp (a b' : Γ) (v) : M (a*b') v = M a (M b' v) := by
    simp only [M,map_mul,Units.val_mul,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec]
  have idM (v) : M 1 v = v := by simp [M]
  have eig : Module.End.HasEigenvalue (M g₀) v₀ :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr (by rwa [Matrix.charpoly_mulVecLin])
  obtain ⟨v,hv⟩ := eig.exists_hasEigenvector
  obtain ⟨eq,nz⟩ := Module.End.hasEigenvector_iff.mp hv
  obtain ⟨t,nt⟩ := Function.ne_iff.mp nz
  let a (g : Γ) := (M g v t) / v t
  have recover (g : Γ) (scale : E) (eqv : M g v = scale • v) : a g = scale := by
    dsimp only [a]
    rw [eqv,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ nt]
  have inv_apply (g : Γ) : M g⁻¹ (M g v) = v := by rw [←comp,inv_mul_cancel,idM]
  have an (g : Γ) (pres : M g v = a g • v) : a g ≠ 0 := by
    intro zero
    apply nz
    rw [←inv_apply g,pres,zero,zero_smul,map_zero]
  have cm : Continuous fun g ↦ M g v := (Units.continuous_val.comp cont).matrix_mulVec continuous_const
  have ca : Continuous a := by
    simpa only [a,div_eq_mul_inv,Function.comp_def] using (continuous_apply t |>.comp cm).mul_const (v t)⁻¹
  let H : Subgroup Γ :=
    { carrier := {g | M g v = a g • v}
      one_mem' := by rw [Set.mem_ofPred_eq,recover 1 1 (by simp [idM]),idM,one_smul]
      mul_mem' := by
        intro z w hz hw
        change M z v = a z • v at hz
        change M w v = a w • v at hw
        have h : M (z*w) v = (a z * a w) • v := by rw [comp,hw,map_smul,hz,smul_smul,mul_comm]
        change M _ v = a _ • v
        rw [recover _ _ h]
        exact h
      inv_mem' := by
        intro g hg
        change M g v = a g • v at hg
        have h : M g⁻¹ v = (a g)⁻¹ • v := by
          have h' := inv_apply g
          rw [hg,map_smul] at h'
          exact (inv_smul_smul₀ (an g hg) _).symm.trans (congrArg ((a g)⁻¹ • ·) h')
        change M _ v = a _ • v
        rw [recover _ _ h]
        exact h }
  have closed : IsClosed (H : Set Γ) := isClosed_eq cm (ca.smul continuous_const)
  have : CompactSpace H := isCompact_iff_compactSpace.mp closed.isCompact
  let charH : H →* Eˣ :=
    { toFun := fun g ↦ Units.mk0 (a g.val) (an _ g.property)
      map_one' := Units.ext (recover 1 1 (by simp [idM]))
      map_mul' := fun z w ↦ Units.ext (recover _ _ (by
        change M (z.val * w.val) v = (a z.val * a w.val) • v
        rw [comp,w.property,map_smul,z.property,smul_smul,mul_comm])) }
  have cval : Continuous (fun g : H ↦ (charH g : E)) := ca.comp continuous_subtypeVal
  have contH : Continuous charH := Units.continuous_iff.mpr ⟨cval,by
    simpa only [Function.comp_def,map_inv] using cval.comp continuous_inv⟩
  have ev : M g₀ v = v₀ • v := Module.End.mem_eigenspace_iff.mp eq
  have valueAt := recover g₀ v₀ ev
  let h : H := ⟨g₀,by change M g₀ v = a g₀ • v; rwa [valueAt]⟩
  obtain ⟨c,hc,geom,frob⟩ := constantFrobenius_hom f x p n card h
  refine ⟨charH.comp c,contH.comp hc,fun g hg ↦ by rw [MonoidHom.comp_apply,geom g hg,map_one],fun y ↦ ?_⟩
  simp only [MonoidHom.comp_apply,frob,map_pow,Units.val_pow_eq_pow_val]
  exact congrArg (· ^ residueDegree f y.val) valueAt

end DimensionGrowth
