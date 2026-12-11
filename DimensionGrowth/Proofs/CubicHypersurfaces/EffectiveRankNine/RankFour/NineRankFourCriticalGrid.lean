/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourCriticalRows
import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryOppositePolar

/-! The equations of the totally isotropic critical incidence come from
actual residue-field lifts of the tangential frequency and gradient. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.NineRankFour
variable {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)]

private theorem tangentGradient {F : Poly k 9} (hom : F.IsHomogeneous 3) (M : Mat k 6) (sym : M.IsSymm)
    (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s c) x t) (h : Vec k 9) :
    front (n:=3) (gradientAt F h)=quadricZeroCentreShift M B (front (n:=3) h) (back (m:=6) h) := by
  let R := splitEndpointCoordinates k 6 3
  have values (x : Vec k 9) : eval x F=quadricZeroCentreModel M B (fun s ↦ eval s c) (R x).1 (R x).2 :=
    (congrArg (fun t ↦ eval t F) (R.symm_apply_apply x)).symm.trans (model _ _)
  funext i
  let a : Vec k 6 := Pi.single i 1
  let A := Fin.append a (0 : Vec k 3)
  have coords : R A=(a,0) := R.apply_symm_apply (a,0)
  have grad := largeTernary_tangentGradient hom R.toLinearMap M sym B bh c ch values A (congrArg Prod.snd coords) h
  change A ⬝ᵥ gradientAt F h=(R A).1 ⬝ᵥ quadricZeroCentreShift M B (R h).1 (R h).2 at grad
  rw [coords] at grad
  change (∑ j : Fin (6+3),A j*gradientAt F h j)=a ⬝ᵥ quadricZeroCentreShift M B (front (n:=3) h) (back (m:=6) h) at grad
  rw [Fin.sum_univ_add] at grad
  simpa [A,a,dotProduct,front,Pi.single_apply,ite_mul,-Fin.natAdd_eq_addNat] using grad

omit [NeZero (2:k)] [NeZero (3:k)] in
private theorem output_map {K : Type} [Field K] (η : k →+* K) (B : Fin 6 → Poly k 3) (p : Vec k 3) :
    quadricZeroCentreOutputs (fun i ↦ MvPolynomial.map η (B i)) (extendVec η p)=extendVec η (quadricZeroCentreOutputs B p) := by
  funext i;exact (MvPolynomial.map_eval η p (B i)).symm

omit [NeZero (2:k)] [NeZero (3:k)] in
private theorem shift_map {K : Type} [Field K] (η : k →+* K) (M : Mat k 6) (B : Fin 6 → Poly k 3)
    (d : Vec k 6) (p : Vec k 3) :
    quadricZeroCentreShift (M.map η) (fun i ↦ MvPolynomial.map η (B i)) (extendVec η d) (extendVec η p)=
      extendVec η (quadricZeroCentreShift M B d p) := by
  funext i
  change 2*η (p 0)*((M.map η)*ᵥextendVec η d) i+eval (extendVec η p) (MvPolynomial.map η (B i))=
    η (2*p 0*(M*ᵥd) i+eval p (B i))
  have mv : ((M.map η)*ᵥextendVec η d) i=η ((M*ᵥd) i) := (η.map_mulVec M d i).symm
  have ev : eval (extendVec η p) (MvPolynomial.map η (B i))=η (eval p (B i)) := (MvPolynomial.map_eval η p (B i)).symm
  rw [mv,ev,map_add,map_mul,map_mul,map_ofNat]

set_option maxHeartbeats 350000 in
/-- All equations other than the chosen normal quadric and nonvanishing
inequality hold over every extension of the residue field. -/
theorem criticalGrid {K : Type} [Field K] (η : k →+* K) {F : Poly k 9} (hom : F.IsHomogeneous 3)
    (M : Mat k 6) (sym : M.IsSymm) (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2)
    (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s c) x t)
    (h w : Vec k 9) (crit : critical F M B h w) (P : Poly K 6)
    (ev : ∀ x : Vec K 6,eval (M.map η*ᵥx) P=quad (M.map η) x) :
    let p := extendVec η (back (m:=6) h);let d := extendVec η (front (n:=3) h)
    let v := extendVec η (front (n:=3) w);let l := extendVec η (back (m:=6) w)
    let O := quadricZeroCentreOutputs (fun i ↦ MvPolynomial.map η (B i)) p
    let T := quadricZeroCentreShift (M.map η) (fun i ↦ MvPolynomial.map η (B i)) d p
    O∈(M.map η).mulVecLin.range ∧ v∈(M.map η).mulVecLin.range ∧ eval T P=0 ∧
      eval v P=0 ∧ eval (T+v) P=0 ∧ dot v d+dot l p=0 := by
  intro p d v l O T
  obtain ⟨y,g,vy,gg⟩ := freeLifts hom M sym B bh c ch model h w crit.1
  obtain ⟨vy0,gg0,orth⟩ := flatLifts M sym h w y g vy gg crit.2.1
  let A := M.map η
  have mv (x : Vec k 6) : A*ᵥextendVec η x=extendVec η (M*ᵥx) := funext fun i ↦ (η.map_mulVec M x i).symm
  have quadmap (x : Vec k 6) : quad A (extendVec η x)=η (quad M x) := by
    change (η ∘ x) ⬝ᵥ A*ᵥextendVec η x=η (x ⬝ᵥ M*ᵥx)
    rw [η.map_dotProduct,mv];rfl
  have output : O=extendVec η (quadricZeroCentreOutputs B (back (m:=6) h)) := output_map η B (back (m:=6) h)
  have shift : T=extendVec η (quadricZeroCentreShift M B (front (n:=3) h) (back (m:=6) h)) :=
    shift_map η M B (front (n:=3) h) (back (m:=6) h)
  have vrep : A*ᵥextendVec η y=v := (mv y).trans (congrArg (extendVec η) vy)
  have grep : A*ᵥextendVec η g=T := (mv g).trans ((congrArg (extendVec η) (gg.trans (tangentGradient hom M sym B bh c ch model h))).trans shift.symm)
  obtain ⟨b,hb⟩ := (zeroLevel_iff_lift M sym B (back (m:=6) h)).mp (fun x ↦ (crit.1 x).2)
  change M*ᵥb=_ at hb
  have plus0 : quad M (g+y)=0 := by
    have eq := Pencil.quad_expand M sym g y 1
    simpa [vy,vy0,gg0,orth] using eq
  have plusrep : A*ᵥextendVec η (g+y)=T+v := by
    change A*ᵥ(fun i ↦ η ((g+y) i))=T+v
    have add : extendVec η (g+y)=extendVec η g+extendVec η y := funext fun i ↦ map_add ..
    rw [show (fun i ↦ η ((g+y) i))=extendVec η (g+y) from rfl,add,mulVec_add,grep,vrep]
  have dq (x : Vec k 6) (z : quad M x=0) : eval (A*ᵥextendVec η x) P=0 := (ev _).trans ((quadmap x).trans ((congrArg η z).trans (map_zero η)))
  refine ⟨⟨extendVec η b,(mv b).trans ((congrArg (extendVec η) hb).trans output.symm)⟩,⟨_,vrep⟩,
    (congrArg (fun x ↦ eval x P) grep.symm).trans (dq g gg0),(congrArg (fun x ↦ eval x P) vrep.symm).trans (dq y vy0),
    (congrArg (fun x ↦ eval x P) plusrep.symm).trans (dq (g+y) plus0),?_⟩
  have add : dot (front (n:=3) w) (front (n:=3) h)+dot (back (m:=6) (n:=3) w) (back (m:=6) (n:=3) h)=dot w h := by
    change _=∑ i : Fin (6+3),w i*h i;rw [Fin.sum_univ_add];rfl
  have dotmap {m : ℕ} (x y : Vec k m) : dot (extendVec η x) (extendVec η y)=η (dot x y) := (η.map_dotProduct x y).symm
  rw [show dot v d=_ from dotmap (front (m:=6) (n:=3) w) (front (m:=6) (n:=3) h),show dot l p=_ from dotmap (back (m:=6) (n:=3) w) (back (m:=6) (n:=3) h),←map_add,add,crit.2.2.2,map_zero]

end DimensionGrowth.NineRankFour
