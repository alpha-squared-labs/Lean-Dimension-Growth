/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourOpenRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourLinearRayRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourSilentChart
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalSingleCurveRows
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalGroundPencil

/-! Pulling back the silent frequency and normal line incidence to the
original shift and twist gives the final closed-displacement top row. -/
public noncomputable section
open Module Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.NineRankFour
open Pencil
variable {k : Type} [Field k]

private def silentRegroup : Vec k (9+9) →ₗ[k] Vec k (3+(6+(3+6))) :=
  LinearMap.funLeft k k (Fin.append (fun i : Fin 3 ↦ (i.natAdd 6).castAdd 9)
    (Fin.append (fun i : Fin 6 ↦ (i.castAdd 3).natAdd 9)
      (Fin.append (fun i : Fin 3 ↦ (i.natAdd 6).natAdd 9) (fun i : Fin 6 ↦ (i.castAdd 3).castAdd 9))))

private theorem silentRegroup_apply (d v : Vec k 6) (p l : Vec k 3) :
    silentRegroup (Fin.append (Fin.append d p) (Fin.append v l))=Fin.append p (Fin.append v (Fin.append l d)) := by
  funext i
  change (Fin.append (Fin.append d p) (Fin.append v l)) (Fin.append _ (Fin.append _ (Fin.append _ _)) i)=_
  cases i using Fin.addCases with
  | left i => simp only [Fin.append_left,Fin.append_right]
  | right i =>
    cases i using Fin.addCases with
    | left i => simp only [Fin.append_right,Fin.append_left]
    | right i => cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right]

private theorem silentRegroup_onto : Function.Surjective (silentRegroup (k:=k)) := by
  intro z
  let p := front (n:=15) z;let t := back (m:=3) z
  let v := front (n:=9) t;let w := back (m:=6) t
  let l := front (n:=6) w;let d := back (m:=3) w
  refine ⟨Fin.append (Fin.append d p) (Fin.append v l),?_⟩
  rw [silentRegroup_apply,show Fin.append l d=w from Fin.append_castAdd_natAdd,
    show Fin.append v w=t from Fin.append_castAdd_natAdd,show Fin.append p t=z from Fin.append_castAdd_natAdd]

theorem silentSupport [NeZero (2:k)] [NeZero (3:k)] (F : Poly k 9) (hom : F.IsHomogeneous 3)
    (M : Mat k 6) (sym : M.IsSymm) (rk : M.rank=4) (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2)
    (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s c) x t)
    (q : Vec k 3) (first : q 0=1) (m : Vec k 6) (W R : Submodule k (Vec k 3)) (rW : finrank k W≤1) (rR : finrank k R≤1)
    (land : ∀ p : Vec k 3,p 0=0 → quadricRadicalZeroLevel M B p → p∈W ∨ p∈R) :
    ∃ S : Set (Vec (Alg k) (9+9)),complexity S 84 ∧ codimAtLeast S 7 ∧ ∀ z : Vec k (9+9),
      critical F M B (front z) (back z) → back (m:=6) (n:=3) (front (n:=9) z) 0=0 → rayLinear q m (back z)=0 → geomGrid S z := by
  let K := Alg k;let η := algebraMap k K;let A := M.map η
  let : NeZero (2:K) := ⟨by simpa only [←map_ofNat η 2] using (map_ne_zero η).mpr (NeZero.ne (2:k))⟩
  obtain ⟨P,ph,ev⟩ := dualQuadric A (sym.map η)
  have rank : A.rank=4 := (RegularRadical.matrixRank_map M η).trans rk
  let q' := extendVec η q;let m' := extendVec η m
  have unit : q' 0=1 := (congrArg η first).trans (map_one η)
  have line (V : Submodule k (Vec k 3)) (rv : finrank k V≤1) := silentChart A (sym.map η) rank P ph ev (baseSpace V) ((baseSpace_finrank V).le.trans rv) q' unit m'
  obtain ⟨Z,cZ,dZ,hitZ⟩ := line W rW
  obtain ⟨Y,cY,dY,hitY⟩ := line R rR
  have cd : codimAtLeast (Z∪Y) 7 := Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=11) (dimAtMost_union dZ dY)⟩
  refine ⟨silentRegroup ⁻¹' (Z∪Y),complexity_linearPullback silentRegroup (complexity_union_add cZ cY),
    codimAtLeast_surjectivePreimage silentRegroup silentRegroup_onto cd,?_⟩
  intro z crit first0 silent
  let h := front (n:=9) z;let w := back (m:=9) z
  let p := back (m:=6) (n:=3) h;let d := front (m:=6) (n:=3) h
  let v := front (m:=6) (n:=3) w;let l := back (m:=6) (n:=3) w
  have extApp {m n : ℕ} (x : Vec k m) (y : Vec k n) : extendVec η (Fin.append x y)=Fin.append (extendVec η x) (extendVec η y) := by
    funext i;cases i using Fin.addCases <;> simp only [extendVec,Fin.append_left,Fin.append_right]
  change silentRegroup (extendVec η z)∈Z∪Y
  rw [←show Fin.append h w=z from Fin.append_castAdd_natAdd,←show Fin.append d p=h from Fin.append_castAdd_natAdd,
    ←show Fin.append v l=w from Fin.append_castAdd_natAdd,extApp,extApp,extApp,silentRegroup_apply,Set.mem_union,hitZ,hitY]
  have facts := criticalGrid η hom M sym B bh c ch model h w crit P ev
  have sl : 2*dot (extendVec η l) q'-dot m' (extendVec η v)=0 := by
    have ds {n : ℕ} (a b : Vec k n) : dot (extendVec η a) (extendVec η b)=η (dot a b) := (η.map_dotProduct a b).symm
    change 2*q 0*dot l q-dot m v=0 at silent
    rw [first,mul_one] at silent
    rw [show dot (extendVec η l) q'=_ from ds l q,show dot m' (extendVec η v)=_ from ds m v]
    simpa only [map_sub,map_mul,map_ofNat,map_zero] using congrArg η silent
  have contain (V : Submodule k (Vec k 3)) (hp : p∈V) : extendVec η p∈baseSpace V := Submodule.subset_span ⟨p,hp,rfl⟩
  exact (land p first0 (fun a ↦ (crit.1 a).2)).imp (fun hp ↦ ⟨contain W hp,facts.2.1,facts.2.2.2.1,sl,facts.2.2.2.2.2⟩)
    (fun hp ↦ ⟨contain R hp,facts.2.1,facts.2.2.2.1,sl,facts.2.2.2.2.2⟩)

theorem silentRows [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (odd : ringChar k≠2)
    (F : Poly k 9) (hom : F.IsHomogeneous 3) (M : Mat k 6) (sym : M.IsSymm) (rk : M.rank=4)
    (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (ess : quadricZeroCentreTangentEssential M B)
    (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s c) x t)
    (q : Vec k 3) (first : q 0=1) (m : Vec k 6) (W R : Submodule k (Vec k 3)) (rW : finrank k W≤1) (rR : finrank k R≤1)
    (land : ∀ p : Vec k 3,p 0=0 → quadricRadicalZeroLevel M B p → p∈W ∨ p∈R)
    (ψ : AddChar k ℂ) (nt : ψ≠1) : fitsFifth (fun z : Vec k (9+9) ↦
      if critical F M B (front z) (back z) ∧ back (m:=6) (n:=3) (front (n:=9) z) 0=0 ∧ rayLinear q m (back z)=0 then
        scalarPlaneAverage (quadricPhysicalPair F ψ (front z) (back z)) else 0) 2 (18+Fintype.card Bool*(18+max 19 84)+Fintype.card Bool) := by
  obtain ⟨S,cx,cd,on⟩ := silentSupport F hom M sym rk B bh c ch model q first m W R rW rR land
  apply MovingRadical.supportedFifthRows 7 84 7 (by decide) 6 2 (by norm_num) (by norm_num) (by decide) S cx cd _
  · intro z
    split_ifs
    swap
    · rw [norm_zero];exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    let T := quadricPhysicalPair F ψ (front (n:=9) z) (back (m:=9) z)
    let q := residueSize k
    have bd : ∑ s,‖T s‖ ≤ (Fintype.card (Vec k 2):ℝ)*(2*q^6) := by
      simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun s _ ↦ coarse_pair F M sym rk B bh ess _ model ψ nt odd (front z) (back z) s)
    have card : (Fintype.card (Vec k 2):ℝ)=q^2 := by simp [Vec,q,residueSize,Fintype.card_fun]
    rw [card] at bd
    have pos : 0<q := Nat.cast_pos.mpr Fintype.card_pos
    rw [scalarPlaneAverage,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
    change q⁻¹^2*‖∑ s,T s‖≤2*q^(6:ℝ)
    rw [show (6:ℝ)=((6:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans bd) (sq_nonneg _)).trans_eq (by field_simp)
  · intro z nz
    by_contra miss
    have off : ¬(critical F M B (front z) (back z) ∧ back (m:=6) (n:=3) (front (n:=9) z) 0=0 ∧ rayLinear q m (back z)=0) := fun pf ↦ miss (on z pf.1 pf.2.1 pf.2.2)
    exact nz (ite_eq_right off)

end DimensionGrowth.NineRankFour
