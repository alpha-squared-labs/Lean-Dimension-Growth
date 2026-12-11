/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldPencilHighRoots

/-! On a rank-six slice, a total Hessian of rank at most six would have
the same image as its tangential columns. Reflection in a critical centre
then forces both generating quadrics to be constant on a level of one.
The argument includes the critical value zero and a singular tangential block. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.Pencil

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {m n : ℕ}

omit [IsAlgClosed k] in
private theorem tangentImages (P : Pencil k m) {F : Poly k n} (hom : F.IsHomogeneous 3)
    (R : Vec k n →ₗ[k] (Vec k m × Vec k 2)) (values : P.evaluationInFrame F R)
    (J : (Vec k m × Vec k 2) →ₗ[k] Vec k n) (right : ∀ z,R (J z)=z) (p : Vec k n)
    (full : (hessian F p).rank≤(P.matrix (R p).2).rank) :
    ∀ v,∃ w : Vec k m,hessian F p *ᵥ J (w,0)=hessian F p *ᵥ v := by
  let L := J.comp (LinearMap.inl k (Vec k m) (Vec k 2))
  let H := (hessian F p).mulVecLin
  let T := H.comp L
  let M := P.matrix (R p).2
  have ker : T.ker≤M.mulVecLin.ker := by
    intro u hu
    funext i
    have eq := P.tangentLift_pair hom R values J right p (Pi.single i 1) u
    rw [show hessian F p *ᵥ J (u,0)=0 from hu,dotProduct_zero] at eq
    simpa using (mul_eq_zero.mp eq.symm).resolve_left (by norm_num : (2:k)≠0)
  have le := Submodule.finrank_mono ker
  have mr := M.mulVecLin.finrank_range_add_finrank_ker
  have tr := T.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at mr
  rw [finrank_fin_fun] at tr
  have eq : T.range=H.range := by
    apply Submodule.eq_of_le_of_finrank_le (LinearMap.range_comp_le_range ..)
    change finrank k (hessian F p).mulVecLin.range≤finrank k T.range
    rw [finrank_range_mulVecLin]
    apply full.trans
    have ranks {a b r s : ℕ} (left : r+a=m) (right : s+b=m) (order : b≤a) : r≤s := by omega
    exact ranks mr tr le
  intro v
  exact (show H v∈T.range from eq.symm ▸ LinearMap.mem_range_self H v)

omit [IsAlgClosed k] [CharZero k] in
private theorem reflectedHessian {F : Poly k n} (hom : F.IsHomogeneous 3) (a x : Vec k n) :
    hessian F (a+x) *ᵥ (a-x)=hessian F a *ᵥ a-hessian F x *ᵥ x := by
  rw [←cubicHessianMap_apply hom,map_add,cubicHessianMap_apply hom,cubicHessianMap_apply hom,
    add_mulVec,mulVec_sub,mulVec_sub,cubicHessian_mul_swap hom x a]
  abel

/-- On a rank-six member in the small-Gauss branch, every other
quadric of the pencil is constant on the same affine level in
centred tangential coordinates. -/
theorem sixMember_simultaneousLevel (P : Pencil k m) {F : Poly k n} (hom : F.IsHomogeneous 3)
    (on : ∀ z,eval z F=0 → (hessian F z).rank≤6) (model : P.hasModel F)
    (t : Vec k 2) (six : (P.matrix t).rank=6) :
    ∃ c : k,∀ s : Vec k 2,∃ d : k,∀ x : Vec k m,quad (P.matrix t) x=c → quad (P.matrix s) x=d := by
  obtain ⟨R,onto,values⟩ := model
  obtain ⟨J,inv⟩ := R.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have right (v) : R (J v)=v := DFunLike.congr_fun inv _
  let L := J.comp (LinearMap.inl k (Vec k m) (Vec k 2))
  have lift (x : Vec k m) : R (L x)=(x,0) := right _
  let H (z : Vec k n) := hessian F z
  have pair (s : Vec k n) (x : Vec k m) : s ⬝ᵥ H (L x) *ᵥ L x=2*quad (P.matrix (R s).2) x :=
    (cubicHessian_triple_swap hom (L x) s (L x)).trans (P.tangentLift_pair hom R values J right s x x)
  have tang (x z : Vec k m) : L z ⬝ᵥ H (L x) *ᵥ L x=0 := by
    rw [pair,lift]; simp [matrix,quad,dot]
  have liftImages (z : Vec k n) (normal : (R z).2=t) (root : eval z F=0) (a : Vec k n) :
      ∃ w : Vec k m,H z *ᵥ L w=H z *ᵥ a :=
    P.tangentImages hom R values J right z ((on z root).trans_eq (by rw [normal,six])) a
  obtain ⟨x,root,_⟩ := affineQuadric_linearLevels (P.matrix t) ((P.sym₀.smul _).add (P.sym₁.smul _))
    (by omega) (fun i ↦ eval t (P.b i)) (eval t P.C) 0 0
  let p := J (x,t)
  have rp : R p=(x,t) := right _
  have fp : eval p F=0 := by rw [values,rp]; exact root
  obtain ⟨w,hit⟩ := liftImages p (congrArg Prod.snd rp) fp p
  let e := L ((2:k)⁻¹ • w)
  let a := p-e
  have double : (2:k) • e=L w := by simp [e,map_smul,smul_smul]
  have normal : (R a).2=t := by simp [a,e,rp,lift]
  have eq : H a *ᵥ a=H e *ᵥ e := sub_eq_zero.mp (by
    rw [←reflectedHessian hom a e,show a+e=p by simp [a]]
    have diff : a-e=p-L w := by rw [←double,two_smul]; dsimp [a]; abel
    rw [diff,mulVec_sub,show hessian F p *ᵥ L w=hessian F p *ᵥ p from hit,sub_self])
  have critical (v : Vec k m) : L v ⬝ᵥ H a *ᵥ a=0 := by rw [eq];exact tang _ v
  have pol (v : Vec k m) : eval a (polar F (L v))=0 := by
    have atA := critical v
    change L v ⬝ᵥ hessian F a *ᵥ a=0 at atA
    rw [cubicHessian_mul_self hom,dotProduct_smul,smul_eq_mul] at atA
    exact (eval_polar_eq_dot_gradient ..).trans ((mul_eq_zero.mp atA).resolve_left (by norm_num))
  have vanish (v : Vec k m) : eval (L v) F=0 := by
    have g (i : Fin m) : eval (0 : Vec k 2) (P.b i)=0 := by
      rw [eval_zero]; exact (P.bquad i).coeff_eq_zero (d:=0) (by simp)
    have f : eval (0 : Vec k 2) P.C=0 := by
      rw [eval_zero]; exact P.cubic.coeff_eq_zero (d:=0) (by simp)
    rw [values,lift]
    change quad (P.matrix 0) v+dot (fun i ↦ eval 0 (P.b i)) v+eval 0 P.C=0
    simp only [g,f]; simp [matrix,quad,dot]
  refine ⟨-eval a F,fun s ↦ ⟨(2:k)⁻¹*(J (0,s) ⬝ᵥ H a *ᵥ a),?_⟩⟩
  intro v level
  let z := a+L v
  have nz : (R z).2=t := by simp [z,lift,normal]
  have fz : eval z F=0 := by
    have first := P.model_tangentPolar hom R values (congrArg Prod.snd (lift v)) a
    rw [lift,normal] at first
    rw [show z=a+L v from rfl,cubic_add_polars hom,vanish,pol,first,level];ring
  have test (b : Vec k n) : H z *ᵥ b=0 → b ⬝ᵥ H z *ᵥ (a-L v)=0 := by
    intro hb
    rw [(hessian_isSymm F z).dotProduct_mulVec_comm,hb,dotProduct_zero]
  have id : H z *ᵥ (a-L v)=H a *ᵥ a-H (L v) *ᵥ L v := reflectedHessian hom a (L v)
  have killed : H z *ᵥ (a-L v)=0 := by
    funext i
    obtain ⟨y,im⟩ := liftImages z nz fz (Pi.single i 1)
    have dead := test (Pi.single i 1-L y) (by rw [mulVec_sub,im,sub_self])
    rw [sub_dotProduct] at dead
    have tanZero : L y ⬝ᵥ H z *ᵥ (a-L v)=0 := by rw [id,dotProduct_sub,critical,tang,sub_self]
    simpa [tanZero] using dead
  have same : H a *ᵥ a=H (L v) *ᵥ L v := sub_eq_zero.mp (id.symm.trans killed)
  rw [same,pair,right]
  field_simp

end DimensionGrowth.Pencil
