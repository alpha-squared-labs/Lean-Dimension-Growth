/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.RetainedSections.RetainedTangentFrame
public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.ScaledTaylorModel

/-! The linear term of the divided Taylor equation on the kernel of the
reduced tangent frame. The same frame controls the archimedean widths and
spans the full tangent congruence lattice locally at the chosen prime. -/

public noncomputable section
open NumberField Module Matrix MvPolynomial
namespace DimensionGrowth

/-- Divide the row of first derivatives by one local uniformizer. A single
scalar outside the prime clears denominators. The resulting row is nonzero
on every nonzero vector in the kernel of the reduced frame matrix. -/
theorem TangentResidueFrame.dividedGradient {K k : Type} [Field K] [NumberField K] [Field k]
    {red : 𝓞 K →+* k} (sur : Function.Surjective red) {f : Poly (𝓞 K) 3} {a : Vec (𝓞 K) 3}
    (F : TangentResidueFrame red f a) :
    let d := fun i ↦ eval a (pderiv i f)
    (red ∘ d) ≠ 0 → ∃ (t : 𝓞 K) (u : Vec (𝓞 K) 3), red t ≠ 0 ∧
      t • (d ᵥ* F.A) = F.π • u ∧
      ∀ v : Vec k 3, F.A.map red *ᵥ v = 0 → (red ∘ u) ⬝ᵥ v = 0 → v = 0 := by
  classical
  intro d smooth
  let row := d ᵥ* F.A
  let G : Poly (𝓞 K) 3 := ∑ j, C (row j) * X j
  have van (j) : red (row j) = 0 := (red.map_vecMul F.A d j).trans (congrFun F.tangent j)
  have reduced : map red G = 0 := by simp [G,van]
  obtain ⟨t,unit,D,eq⟩ := primeDenominator_polynomial red F.π F.ram F.simple G reduced
  let u (j : Fin 3) := eval (Pi.single j 1) D
  have values (j : Fin 3) : eval (Pi.single j 1) G = row j := by
    change eval (Pi.single j 1) (∑ i, C (row i) * X i) = _
    simp only [map_sum,map_mul,eval_C,eval_X]
    exact dotProduct_single_one row j
  have scale : t • row = F.π • u := funext fun j ↦ by
    simpa only [Pi.smul_apply,smul_eq_mul,map_mul,eval_C,values,u] using congrArg (eval (Pi.single j 1)) eq
  refine ⟨t,u,unit,scale,?_⟩
  obtain ⟨s,us,lift⟩ := F.saturated
  obtain ⟨i,di⟩ : ∃ i, red (d i) ≠ 0 := by
    by_contra! none
    exact smooth (funext none)
  let y : Vec (𝓞 K) 3 := Pi.single i F.π
  have zy : red ∘ y = 0 := by
    funext j
    by_cases h : i = j <;> simp [y,h,F.ram]
  obtain ⟨z,hz⟩ := lift y (by rw [zy,dotProduct_zero])
  let v := red ∘ z
  let M := F.A.map red
  have ker : M *ᵥ v = 0 := by
    rw [show M *ᵥ v = red ∘ (F.A *ᵥ z) from (funext (red.map_mulVec F.A z)).symm,hz]
    exact funext fun j ↦ by
      change red (s * y j) = 0
      rw [map_mul,show red (y j) = 0 from congrFun zy j,mul_zero]
  have nπ : F.π ≠ 0 := fun h ↦ F.simple (h ▸ (RingHom.ker red ^ 2).zero_mem)
  have pair : u ⬝ᵥ z = t*s*d i := by
    apply mul_left_cancel₀ nπ
    calc
      F.π*(u ⬝ᵥ z) = (t • row) ⬝ᵥ z := by rw [scale,smul_dotProduct,smul_eq_mul]
      _ = t*(d ⬝ᵥ (s • y)) := by rw [smul_dotProduct,smul_eq_mul,← hz,dotProduct_mulVec]
      _ = F.π*(t*s*d i) := by rw [dotProduct_smul,smul_eq_mul,dotProduct_single]; ring
  have nv : (red ∘ u) ⬝ᵥ v ≠ 0 := by
    rw [show (red ∘ u) ⬝ᵥ v = red (u ⬝ᵥ z) from (red.map_dotProduct u z).symm,pair,map_mul,map_mul]
    exact mul_ne_zero (mul_ne_zero unit us) di
  let V := LinearMap.ker M.mulVecLin
  let w : V := ⟨v,ker⟩
  have nw : w ≠ 0 := fun h ↦ nv (by change (red ∘ u) ⬝ᵥ (w : Vec k 3) = 0; rw [h]; exact dotProduct_zero _)
  let : Nontrivial V := ⟨⟨w,0,nw⟩⟩
  have rank := tangentRank_of_clearedLifts red sur (red ∘ d) smooth F.A s us lift
  rw [← finrank_range_mulVecLin] at rank
  have nullity := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at nullity
  have pos : 0 < finrank k V := Module.finrank_pos
  have dim : finrank k V = 1 := by
    change 2 ≤ finrank k M.mulVecLin.range at rank
    change finrank k M.mulVecLin.range + finrank k V = 3 at nullity
    omega
  intro x hx dx
  obtain ⟨b,hb⟩ := exists_smul_eq_of_finrank_eq_one dim nw (⟨x,hx⟩ : V)
  have h : b • v = x := congrArg Subtype.val hb
  rw [← h,dotProduct_smul,smul_eq_mul] at dx
  rw [← h,(mul_eq_zero.mp dx).resolve_right nv,zero_smul]

end DimensionGrowth
