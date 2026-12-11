/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.ConjugateModels.SixOutputConjugateUniform
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.SixConjugatePairedRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPair

/-! The four nonopposite rows in the original coordinates for a descended
five-plus-two-plus-three presentation with a codimension-eight high row. -/
@[expose] public noncomputable section
open Matrix
open scoped Classical
namespace DimensionGrowth.SixOutputConjugate

def table : List (ℝ × ℕ) := [(5,0),(6,2),(13/2,5),(7,8)]

theorem table_budget (a : ℝ × ℕ) (ha : a∈table) : 6*a.1-a.2≤34 := by
  simp only [table,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl <;> norm_num

private def order : Fin 20 → Fin 20 := ![2,3,4,17,18,19,5,6,7,8,9,10,11,12,13,14,0,1,15,16]

/-- Four original-coordinate rows from one high-row support in the packed frame. -/
theorem original_rows_of_high (b c : ℕ) (H : ℝ) : ∃ (B : ℕ) (C : ℝ),0<C ∧
    ∀ (k : Type) [Field k] [Fintype k] (E : Endpoint k 10 6 4) (indep : LinearIndependent (Alg k) E.H),
      (endpointNormalForms E indep).genericallyFinite → ringChar k≠2 → complexity E.openSet b →
      (∀ x∈E.normalOpen,(fun i ↦ MvPolynomial.eval x (E.H i))≠0) → ∀ (M : SixPolarBinaryModel k)
      (e : Vec k 10 ≃ₗ[k] (Vec k 5 × Vec k (2+3))),
      (∀ a w x,MvPolynomial.eval (e.symm (a,Fin.append w x)) E.F=dot a (M.ternary.mapValue x)+M.tailValue w x) →
      (∀ y,geomGrid E.openSet y ↔ M.ternary.mapValue (back (m:=2) (e y).2)≠0) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → (∃ S : Set (Vec (Alg k) 20),complexity S c ∧ codimAtLeast S 8 ∧
        ∀ p l v d h w,¬geomGrid S (pack p l v d h w) → ‖trace M ψ p l v d h w‖≤H*residueSize k^6*Real.sqrt (residueSize k)) →
      rows (fun z ↦ E.original ψ (front (m:=10) (n:=10) z) (back (m:=10) (n:=10) z) true) table B C := by
  obtain ⟨L,m,pos,low⟩ := sixQuaternary_pairLowRows b
  obtain ⟨A,n,_,mid⟩ := sixQuaternary_pairHighSupport b
  obtain ⟨U,_,uni⟩ := trace_uniform
  let C := max (max L A) (max H U)
  let B := 21+m+n+(20+c)
  refine ⟨B,C,pos.trans_le ((le_max_left ..).trans (le_max_left ..)),?_⟩
  intro k _ _ E indep gen odd bounded nz M e form mask ψ nt high
  obtain ⟨X,cx,dx,first⟩ := low k E indep odd bounded
  obtain ⟨Y,cy,dy,second⟩ := mid k E indep gen odd bounded nz
  obtain ⟨S,cs,ds,third⟩ := high
  let R := normalPair_twistFrame e
  let L₀ := (LinearMap.funLeft k k order).comp R.toLinearMap
  let φ := algebraMap k (Alg k)
  let P := (L₀.toMatrix'.map φ).mulVecLin
  have onto := geometricQuotient_surjective L₀
    ((LinearMap.funLeft_surjective_of_injective k k order (by decide : Function.Injective order)).comp R.surjective)
  let T (a : ℝ × ℕ) : Set (Vec (Alg k) 20) := if a.2=0 then Set.univ else if a.2=2 then X else if a.2=5 then Y else P ⁻¹' S
  have comp : complexity (Set.univ : Set (Vec (Alg k) 20)) 21 := by
    let W : Chart (Alg k) 20 := ⟨[],[]⟩
    exact ⟨by decide,[W],by simp,by simp [W,Chart.bounded],by simp [W,Chart.carrier]⟩
  refine ⟨T,?_,?_⟩
  · intro a ha
    simp only [table,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · exact ⟨comp.enlarge (by dsimp [B];omega),Or.inr ⟨by decide,(affineDim_univ 20).le⟩⟩
    · exact ⟨cx.enlarge (by dsimp [B];omega),dx⟩
    · exact ⟨cy.enlarge (by dsimp [B];omega),dy⟩
    · exact ⟨(complexity_linearPullback P cs).enlarge (by dsimp [B];omega),codimAtLeast_surjectivePreimage P onto ds⟩
  intro z
  let h := front (n:=10) z
  let l := back (m:=10) z
  let D := (e h).1
  let hw : Vec k 2 := front (e h).2
  let p : Vec k 3 := back (e h).2
  let v := normalCovector e l
  let w : Vec k 2 := front (tangentCovector e l)
  let a : Vec k 3 := back (tangentCovector e l)
  let q := residueSize k
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have val : E.original ψ h l true=trace M ψ p a v D hw w := M.originalPair_split E e form mask ψ nt h l
  have eq : Fin.append h l=z := Fin.append_castAdd_natAdd
  have read : P (extendVec φ z)=extendVec φ (pack p a v D hw w) := by
    rw [show P (extendVec φ z)=_ from geometricQuotient_extendVec L₀ z]
    apply congrArg (extendVec φ)
    change (R z) ∘ order=_
    rw [normalPair_twistFrame_apply]
    funext i;fin_cases i <;> rfl
  have relax {r s : ℝ} (small : r≤C) (positive : 0≤s) : r*s≤C*s := mul_le_mul_of_nonneg_right small positive
  by_cases x : geomGrid X z
  swap
  · refine ⟨(5,0),by simp [table],Set.mem_univ _,?_⟩
    have f := (first ψ nt h l).1 (eq ▸ x)
    simpa only [Real.rpow_ofNat] using f.trans (relax ((le_max_left ..).trans (le_max_left ..)) (pow_nonneg qp.le 5))
  by_cases y : geomGrid Y z
  swap
  · refine ⟨(6,2),by simp [table],x,?_⟩
    have f := second ψ nt h l (eq ▸ y)
    simpa only [Real.rpow_ofNat] using f.trans (relax ((le_max_right ..).trans (le_max_left ..)) (pow_nonneg qp.le 6))
  by_cases top : geomGrid S (pack p a v D hw w)
  swap
  · refine ⟨(13/2,5),by simp [table],y,?_⟩
    have f := (third p a v D hw w top).trans (show H*q^6*Real.sqrt q≤C*q^6*Real.sqrt q by
      rw [mul_assoc,mul_assoc];exact relax ((le_max_left ..).trans (le_max_right ..)) (mul_nonneg (pow_nonneg qp.le 6) (Real.sqrt_nonneg q)))
    have power : q^(13/2:ℝ)=q^6*Real.sqrt q := by rw [show (13/2:ℝ)=6+1/2 by norm_num,Real.rpow_add qp,Real.rpow_ofNat,Real.sqrt_eq_rpow]
    change ‖E.original ψ h l true‖≤C*q^(13/2:ℝ)
    rw [val,power,←mul_assoc];exact f
  · refine ⟨(7,8),by simp [table],show P (extendVec φ z)∈S from read ▸ top,?_⟩
    have f := (uni k M ψ nt p a v D hw w).trans (relax ((le_max_right ..).trans (le_max_right ..)) (pow_nonneg qp.le 7))
    change ‖E.original ψ h l true‖≤C*q^(7:ℝ)
    rw [val,Real.rpow_ofNat];exact f

/-- The same table on the original scalar piece, with its prescribed
geometric mask at both endpoints. -/
theorem scalar_rows_of_high {k : Type} [Field k] [Fintype k] (E : Endpoint k 10 6 4) (ψ : AddChar k ℂ)
    {B : ℕ} {C : ℝ} (ordinary : rows (fun z ↦ E.original ψ (front (m:=10) (n:=10) z) (back (m:=10) (n:=10) z) true) table B C) :
    rows (fun z : Vec k 20 ↦ scalarPiece ψ E.F {x | geomGrid E.openSet x} (fun _ _ b r ↦ b*r*(b+r)≠0)
      (front (m:=10) (n:=10) z) (back (m:=10) (n:=10) z)) table B C := by
  simpa only [original_pair_scalarPiece] using ordinary

end DimensionGrowth.SixOutputConjugate
