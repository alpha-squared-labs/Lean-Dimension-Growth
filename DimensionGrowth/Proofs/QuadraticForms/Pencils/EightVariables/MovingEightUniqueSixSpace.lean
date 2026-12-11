/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightAdmissibleOpen
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightTangentKernel
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilMaximalSpace
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOppositeBlock

/-! The tangential six-space in the moving-pencil count in eight effective variables. A
four-dimensional totally isotropic intersection contains the radical of a rank-four member. Its
common radical vector has the prescribed nonzero binary output. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.MovingEightPair
variable {k : Type} [Field k] [Infinite k] [NeZero (2:k)]

private theorem visible_radical_unique (P : Pencil k 6) (minimum : P.minRank 3)
    (peak : ∃ p,4≤(P.matrix p).rank) (w : Vec k 6) (rad : w∈P.commonRadical)
    (visible : (∑ i,w i • P.b i)≠0) (U : Submodule k (Vec k 6 × Vec k 2))
    (large : 6≤finrank k U) (van : ∀ z∈U, quad (P.matrix z.2) z.1+dot (fun i ↦ eval z.2 (P.b i)) z.1+eval z.2 P.C=0) :
    U=(LinearMap.snd k (Vec k 6) (Vec k 2)).ker := by
  let N := (LinearMap.snd k (Vec k 6) (Vec k 2)).comp U.subtype
  let A := (LinearMap.fst k (Vec k 6) (Vec k 2)).comp (U.subtype.comp N.ker.subtype)
  let W := A.range
  have inj : Function.Injective A := by
    intro x y eq
    exact Subtype.ext (Subtype.ext (Prod.ext eq (x.property.trans y.property.symm)))
  have wd : finrank k W=finrank k N.ker := LinearMap.finrank_range_of_inj inj
  have member (x : Vec k 6) : x∈W ↔ (x,(0:Vec k 2))∈U := by
    constructor
    · rintro ⟨z,rfl⟩
      exact (show (A z,(0:Vec k 2))=z.val.val from Prod.ext rfl z.property.symm) ▸ z.val.property
    · exact fun hx ↦ ⟨⟨⟨(x,0),hx⟩,rfl⟩,rfl⟩
  have bound (t : Vec k 2) (ht : t∈N.range) :=
    isotropicSpace_radical_dimension (P.matrix t) ((P.sym₀.smul _).add (P.sym₁.smul _)) W
      (fun x hx ↦ by
        obtain ⟨v,rfl⟩ := ht
        exact P.tangent_isotropic van (x:=v.val.1) (t:=v.val.2) v.property ((member x).mp hx))
  have dims := N.finrank_range_add_finrank_ker
  have cap := Submodule.finrank_le N.range
  rw [finrank_fin_fun] at cap
  have radicalDim (p : Vec k 2) : (P.matrix p).rank+finrank k (P.matrix p).mulVecLin.ker=6 := by
    simpa only [finrank_range_mulVecLin,finrank_fin_fun] using (P.matrix p).mulVecLin.finrank_range_add_finrank_ker
  have meet (p : Vec k 2) : finrank k (W ⊓ (P.matrix p).mulVecLin.ker : Submodule k (Vec k 6))≤
      finrank k (P.matrix p).mulVecLin.ker := Submodule.finrank_mono inf_le_right
  have nr : N.range=⊥ := by
    by_contra nontrivial
    obtain ⟨t,ht,nt⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nontrivial
    have dimN : finrank k N.range=2 := by
      have := minimum t nt
      have := radicalDim t
      have := bound t ht
      have := meet t
      omega
    have sur := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by rw [dimN,finrank_fin_fun]))
    obtain ⟨p,rank⟩ := peak
    have pbound := bound p (LinearMap.range_eq_top.mpr sur ▸ Submodule.mem_top)
    have dimRad := radicalDim p
    have size : finrank k (P.matrix p).mulVecLin.ker ≤
        finrank k (W ⊓ (P.matrix p).mulVecLin.ker : Submodule k (Vec k 6)) := by omega
    have incl : (P.matrix p).mulVecLin.ker≤W := inf_eq_right.mp (Submodule.eq_of_le_of_finrank_le inf_le_right size)
    have all : ∀ q : Vec k 2,w∈(P.matrix q).mulVecLin.ker := by simpa only [Pencil.commonRadical,Submodule.mem_iInf] using rad
    apply visible
    apply P.tangent_output_zero van _ ((member w).mp (incl (all p))) rad
    intro q
    obtain ⟨v,hv⟩ := sur q
    exact ⟨v.val.1,(show (v.val.1,q)=v.val from Prod.ext rfl hv.symm) ▸ v.property⟩
  have inside : U≤(LinearMap.snd k (Vec k 6) (Vec k 2)).ker := fun z hz ↦
    (Submodule.mem_bot k).mp (nr ▸ N.mem_range_self ⟨z,hz⟩)
  apply Submodule.eq_of_le_of_finrank_le inside
  have d := (LinearMap.snd k (Vec k 6) (Vec k 2)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr Prod.snd_surjective,finrank_top,finrank_prod,finrank_fin_fun,finrank_fin_fun] at d
  omega

omit [Infinite k] [NeZero (2:k)] in
private theorem tangential_sym (t : Vec k 2) {M : Mat k 2} (sym : M.IsSymm) : (tangentMatrix t M).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact sym.apply _ _

private def sixPencil (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (hb : ∀ i,(b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2) : Pencil k 6 where
  M₀ := tangentMatrix ![1,0] P.M₀
  M₁ := tangentMatrix ![0,1] P.M₁
  sym₀ := tangential_sym _ P.sym₀
  sym₁ := tangential_sym _ P.sym₁
  b := ![b 0,b 1,H,0,P.b 0,P.b 1]
  bquad i := by fin_cases i <;> first | exact hb _ | exact hH | exact isHomogeneous_zero .. | exact P.bquad _
  C := P.C
  cubic := P.cubic

omit [Infinite k] [NeZero (2:k)] in
private theorem six_matrix (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) (hb hH) (t : Vec k 2) :
    (sixPencil P b H hb hH).matrix t=tangentMatrix t (P.matrix t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sixPencil,Pencil.matrix,tangentMatrix] <;> ring

omit [Infinite k] in
private theorem tangential_rank (t : Vec k 2) (nt : t≠0) (M : Mat k 2) (sym : M.IsSymm) :
    2+M.rank≤(tangentMatrix t M).rank := by
  obtain ⟨i,hi⟩ : ∃ i,t i≠0 := by
    by_contra! zero
    exact nt (funext zero)
  let a := fun _ : Fin 1 ↦ (![0,1] : Fin 2 → Fin 6) i
  let c := fun _ : Fin 1 ↦ (3:Fin 6)
  let x := (![4,5] : Fin 2 → Fin 6)
  let T := tangentMatrix t M
  have bound := MovingEightOpposite.bordered_rank T (tangential_sym t sym) a c x
    (by intro j s; fin_cases i <;> rfl)
    (by intro j s; fin_cases i <;> fin_cases s <;> rfl)
  have unit : (T.submatrix a c).det≠0 := by
    rw [det_fin_one]
    fin_cases i <;> simpa [T,tangentMatrix,a,c,NeZero.ne (2:k)] using hi
  have tail : T.submatrix x x=M := by ext j s; fin_cases j <;> fin_cases s <;> rfl
  simpa only [rank_of_det_ne_zero unit,Fintype.card_fin,mul_one,tail] using bound

private def tangentFrame (k : Type) [Field k] : Vec k 8 ≃ₗ[k] (Vec k 6 × Vec k 2) where
  toFun z := (![z 0,z 1,z 2,z 5,z 6,z 7],![z 3,z 4])
  invFun v := ![v.1 0,v.1 1,v.1 2,v.2 0,v.2 1,v.1 3,v.1 4,v.1 5]
  left_inv z := by funext i; fin_cases i <;> rfl
  right_inv v := by ext i <;> fin_cases i <;> rfl
  map_add' u v := by ext i <;> fin_cases i <;> rfl
  map_smul' a v := by ext i <;> fin_cases i <;> rfl

omit [Infinite k] in
private theorem six_value (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) (hb hH)
    (form : ∀ a y,eval (Fin.append a y) F=dot a (output b H y)+remainder P y) (z : Vec k 8) :
    let D := sixPencil P b H hb hH
    let v := tangentFrame k z
    eval z F=quad (D.matrix v.2) v.1 + dot (fun i ↦ eval v.2 (D.b i)) v.1 + eval v.2 D.C := by
  intro D v
  let a := (![z 0,z 1,z 2] : Vec k 3)
  let y := (![z 3,z 4,z 5,z 6,z 7] : Vec k 5)
  have eq : Fin.append a y=z := by
    funext i; cases i using Fin.addCases (m:=3) (n:=5) with
    | left i => rw [Fin.append_left]; fin_cases i <;> rfl
    | right i => rw [Fin.append_right]; fin_cases i <;> rfl
  rw [←eq,form,show D.matrix v.2=tangentMatrix v.2 (P.matrix v.2) from six_matrix ..]
  simp [v,D,sixPencil,a,y,output,remainder,normal,tangentFrame,quad,dot,tangentMatrix,mulVec,dotProduct,
    Fin.sum_univ_succ]
  field_simp [NeZero.ne (2:k)]
  ring

/-- In the eight effective coordinates the normal kernel is the unique
six-space contained in the moving cubic, including repeated determinant
roots. A candidate projecting onto both normal directions contains the
common radical vector; its binary output H would have to vanish. -/
theorem sixSpace_unique (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (reg : P.regular) (rank : P.minRank 1) (hb : ∀ i,(b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2)
    (base : H≠0) (form : ∀ a y,eval (Fin.append a y) F=dot a (output b H y)+remainder P y)
    (S : Submodule k (Vec k 8)) (large : 6≤finrank k S) (van : ∀ x∈S,eval x F=0) :
    S=(normalProjection k).ker := by
  let D := sixPencil P b H hb hH
  have ranks (t : Vec k 2) (nt : t≠0) : 2+(P.matrix t).rank≤(D.matrix t).rank := by
    rw [show D.matrix t=tangentMatrix t (P.matrix t) from six_matrix ..]
    exact tangential_rank t nt _ ((P.sym₀.smul _).add (P.sym₁.smul _))
  have minimum : D.minRank 3 := fun t ht ↦ (Nat.add_le_add_left (rank t ht) 2).trans (ranks t ht)
  obtain ⟨p,unit⟩ := reg
  have np : p≠0 := by rintro rfl; simp [Pencil.matrix] at unit
  have peak := ranks p np
  rw [rank_of_det_ne_zero unit,Fintype.card_fin] at peak
  let w := (![0,0,1,0,0,0] : Vec k 6)
  have rad : w∈D.commonRadical := by
    simp only [Pencil.commonRadical,Submodule.mem_iInf]
    intro t
    change (D.matrix t) *ᵥ w=0
    rw [show D.matrix t=tangentMatrix t (P.matrix t) from six_matrix ..]
    funext i
    fin_cases i <;> simp [tangentMatrix,w,mulVec,dotProduct,Fin.sum_univ_succ]
  have visible : (∑ i,w i • D.b i)≠0 := by simpa [w,D,sixPencil,Fin.sum_univ_succ] using base
  let e := tangentFrame k
  have unique := visible_radical_unique D minimum ⟨p,peak⟩ w rad visible (S.map e.toLinearMap)
    (large.trans_eq (e.finrank_map_eq S).symm) (by
      rintro _ ⟨x,hx,rfl⟩
      exact (six_value F P b H hb hH form x).symm.trans (van x hx))
  ext x
  have mem : x∈S ↔ e x∈S.map e.toLinearMap := ⟨fun hx ↦ ⟨x,hx,rfl⟩,fun ⟨z,hz,eq⟩ ↦ e.injective eq ▸ hz⟩
  rw [mem,unique]
  change (e x).2=0 ↔ normalProjection k x=0
  rw [show (e x).2=normalProjection k x by funext i; fin_cases i <;> rfl]

end DimensionGrowth.MovingEightPair
