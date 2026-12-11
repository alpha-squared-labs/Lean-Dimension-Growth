/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldPencilActiveRoots

/-! In the presence of an active common-radical polar, the other
directions of a general member's radical cannot move. At a root, all
their Hessian columns lie on a fixed line. Pairing with the base normal
vector detects the scalar on this line; this pairing is constant along
the entire tangential fibre. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.Pencil

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {m n : ℕ}

private theorem constantOnQuadric_linearMap (M : Mat k m) (sym : M.IsSymm) (high : 3≤M.rank)
    (b : Vec k m) (c : k) (f : Vec k m →ₗ[k] Vec k n)
    (constant : ∀ x y,quad M x+dot b x+c=0 → quad M y+dot b y+c=0 → f x=f y) :
    ∀ w,f w=0 := by
  intro w
  funext i
  let l : Module.Dual k (Vec k m) := (LinearMap.proj i).comp f
  obtain ⟨x,hx,ex⟩ := affineQuadric_linearLevels M sym high b c l w
  obtain ⟨y,hy,ey⟩ := affineQuadric_linearLevels M sym high b c l 0
  exact ex.symm.trans ((congrFun (constant x y hx hy) i).trans (ey.trans l.map_zero))

/-- On every parameter where the binary polar of one common direction
is nonzero, the whole member radical must equal the common radical. -/
theorem activeMember_commonKernel (P : Pencil k m) {F : Poly k n} (hom : F.IsHomogeneous 3)
    (on : ∀ z,eval z F=0 → (hessian F z).rank≤6) (R : Vec k n →ₗ[k] (Vec k m × Vec k 2))
    (model : P.evaluationInFrame F R) (J : (Vec k m × Vec k 2) →ₗ[k] Vec k n) (right : ∀ z,R (J z)=z)
    (t : Vec k 2) (three : 3≤(P.matrix t).rank) (a : Vec k m) (ha : a∈P.commonRadical)
    (active : eval (J (0,t)) (polar F (J (a,0)))≠0) :
    (P.matrix t).mulVecLin.ker=P.commonRadical := by
  let L := J.comp (LinearMap.inl k (Vec k m) (Vec k 2))
  let o := J (0,t)
  let h (x : Vec k n) := hessian F x
  let d := h o *ᵥ L a
  have detect : o ⬝ᵥ d≠0 := by
    have eq : o ⬝ᵥ h o *ᵥ L a=2*eval o (polar F (L a)) := by
      rw [cubicHessian_mul_swap hom,show hessian F (L a)=quadricHessian k n (polar F (L a)) from
        (cubicHessianMap_apply hom _).symm]
      exact (quadricHessian_spec (cubicPolar_homogeneous hom _)).2.2 o
    exact eq.trans_ne (mul_ne_zero (by norm_num) active)
  have nd : d≠0 := fun e ↦ detect (by rw [e,dotProduct_zero])
  let M := P.matrix t
  let b (i : Fin m) := eval t (P.b i)
  let c := eval t P.C
  let U := M.mulVecLin.ker.map L
  have sa : a∈M.mulVecLin.ker := (show P.commonRadical≤M.mulVecLin.ker from iInf_le _ t) ha
  apply le_antisymm _ (iInf_le _ t)
  intro u hu
  have imline (x : Vec k m) (root : quad M x+dot b x+c=0) : h (J (x,t)) *ᵥ L u∈k ∙ d := by
    let z := J (x,t)
    have rz : R z=(x,t) := right _
    have fz : eval z F=0 := by rw [model,rz];exact root
    have low := (P.model_radicalHessianRank hom R model L (fun w ↦ right (w,0)) z).trans (on z fz)
    rw [rz] at low
    have bound : M.rank+2*finrank k (U.map (h z).mulVecLin)≤6 := low
    have sm : finrank k (U.map (h z).mulVecLin)≤1 := by change 3≤M.rank at three;omega
    have col : h z *ᵥ L a=d := P.commonRadical_fibreColumn hom R model J right ha x t
    have member : d∈U.map (h z).mulVecLin := col ▸ Submodule.mem_map_of_mem (Submodule.mem_map_of_mem sa)
    have line := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr member)
      (sm.trans_eq (finrank_span_singleton nd).symm)
    exact line.symm ▸ Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hu)
  have split (x : Vec k m) : J (x,t)=L x+o := by
    change J (x,t)=J (x,0)+J (0,t);rw [←map_add];congr 1;ext <;> simp
  let f := (h (L u)).mulVecLin.comp L
  have columns (x : Vec k m) : h (J (x,t)) *ᵥ L u=f x+h (L u) *ᵥ o := by
    rw [show h (J (x,t)) *ᵥ L u=h (L u) *ᵥ J (x,t) from cubicHessian_mul_swap hom ..,split,mulVec_add];rfl
  have projected (x : Vec k m) : o ⬝ᵥ f x=0 := by
    change o ⬝ᵥ hessian F (L u) *ᵥ L x=0
    rw [cubicHessian_mul_swap hom,cubicHessian_triple_swap hom]
    have eq := P.tangentLift_pair hom R model J right o x u
    rw [show R o=(0,t) from right _,show (P.matrix (0,t).2) *ᵥ u=0 from hu,dotProduct_zero,mul_zero] at eq
    exact eq
  have zero := constantOnQuadric_linearMap M ((P.sym₀.smul _).add (P.sym₁.smul _)) three b c f (by
    intro x y hx hy
    have mem := (k ∙ d).sub_mem (imline x hx) (imline y hy)
    rw [columns,columns,add_sub_add_right_eq_sub] at mem
    obtain ⟨s,es⟩ := Submodule.mem_span_singleton.mp mem
    have scalar : s*(o ⬝ᵥ d)=0 := by
      rw [←smul_eq_mul,←dotProduct_smul,es,dotProduct_sub,projected,projected,sub_self]
    rw [(mul_eq_zero.mp scalar).resolve_right detect,zero_smul] at es
    exact sub_eq_zero.mp es.symm)
  change u∈⨅ s : Vec k 2,(P.matrix s).mulVecLin.ker
  rw [Submodule.mem_iInf]
  intro s
  funext i
  let w : Vec k m := Pi.single i 1
  let z := J (0,s)
  have eq := P.tangentLift_pair hom R model J right z w u
  have dead : L w ⬝ᵥ hessian F z *ᵥ L u=0 := by
    rw [cubicHessian_mul_swap hom,(hessian_isSymm F _).dotProduct_mulVec_comm,
      show hessian F (L u) *ᵥ L w=0 from zero w,dotProduct_zero]
  rw [show J (w,0) ⬝ᵥ hessian F z *ᵥ J (u,0)=0 from dead,show R z=(0,s) from right _] at eq
  simpa [w] using (mul_eq_zero.mp eq.symm).resolve_left (by norm_num : (2:k)≠0)

end DimensionGrowth.Pencil
