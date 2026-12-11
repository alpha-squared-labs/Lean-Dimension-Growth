/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.ResidualPencilHeights
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! If a pencil has a smooth member, its grid tests span the complete
space of binary cubics. A point z on the residual line supplies a fixed
linear factor times all binary squares. Basepoint freeness then supplies
the fourth dimension. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k]

/-- An arbitrary evaluation on quadrics is a linear combination of the
fixed grid evaluations, with the same weights for every quadric. -/
private theorem quadraticGrid_interpolate (v : Vec k 4) :
    ∃ a : (Fin 4 → Fin 3) → k, ∀ G : Poly k 4, G.IsHomogeneous 2 →
      eval v G = ∑ i, a i * eval (quadraticGridPoint i) G := by
  classical
  let H := homogeneousSubmodule (Fin 4) k 2
  let ev (w : Vec k 4) := (aeval (R := k) w).toLinearMap.comp H.subtype
  let f := LinearMap.pi (fun i : Fin 4 → Fin 3 ↦ ev (quadraticGridPoint i))
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro g h
    change g = 0
    apply Subtype.ext
    by_contra n
    obtain ⟨i,hi⟩ := boundedQuadraticValue g.val n (show g.val.IsHomogeneous 2 from g.property).totalDegree_le
    exact hi (congrFun (LinearMap.mem_ker.mp h) i)
  obtain ⟨r,inv⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let l := (ev v).comp r
  refine ⟨fun i ↦ l (Pi.single i 1),fun G hom ↦ ?_⟩
  let g : H := ⟨G,hom⟩
  have expand : (∑ i, f g i • Pi.single i (1:k)) = f g := by
    funext i; simp [Pi.single_apply,mul_ite]
  have eq := congrArg l expand
  rw [map_sum] at eq
  have atG : l (f g) = eval v G := by
    change ev v (r (f g)) = _
    rw [show r (f g) = g from DFunLike.congr_fun inv g]
    rfl
  rw [← atG,← eq]
  exact Finset.sum_congr rfl fun i _ ↦ (l.map_smul _ _).trans (mul_comm ..)

/-- Over the ground field an irreducible ternary quadratic cannot vanish
on every vector of a rational line. Polarization gives a factorization
over the same field if it does. -/
theorem ternaryQuadric_nonzero_on_line (Q : Poly k 3) (hom : Q.IsHomogeneous 2) (irr : Irreducible Q)
    (m : Module.Dual k (Vec k 3)) (nm : m ≠ 0) : ∃ x : Vec k 3, m x = 0 ∧ eval x Q ≠ 0 := by
  by_contra! vanish
  obtain ⟨e,he⟩ := (LinearMap.surjective_iff_ne_zero.mpr nm) 1
  obtain ⟨B⟩ := quadraticPolar_exists hom
  let l := B.form e - eval e Q • m
  have factor : Q = functionalPolynomial m * functionalPolynomial l := by
    apply MvPolynomial.funext
    intro x
    have van := vanish (x - m x • e) (by simp [he])
    have d := B.diagonal (x - m x • e)
    rw [van,mul_zero] at d
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at d
    rw [map_mul,eval_functionalPolynomial,eval_functionalPolynomial]
    change eval x Q = m x * (B.form e x - eval e Q * m x)
    rw [B.symm.eq x e,B.diagonal e,B.diagonal x] at d
    linear_combination d / 2
  have nonunit (f : Module.Dual k (Vec k 3)) : ¬ IsUnit (functionalPolynomial f) := by
    intro h
    have unit := h.map (eval (0 : Vec k 3))
    simp only [eval_functionalPolynomial,map_zero,not_isUnit_zero] at unit
  exact (irr.isUnit_or_isUnit factor).elim (nonunit m) (nonunit l)

namespace CubicLinePencil
variable {F : Poly k 4} {L : Submodule k (Vec k 4)} (P : CubicLinePencil F L)

theorem incidenceForm_mem_gridSpan (v w : Vec k 4) :
    P.incidenceForm v w ∈ Submodule.span k (Set.range P.gridForm) := by
  obtain ⟨a,ha⟩ := quadraticGrid_interpolate v
  obtain ⟨b,hb⟩ := quadraticGrid_interpolate w
  let u (i : Fin 4 → Fin 3) := (quadraticGridPoint i : Vec k 4)
  have eq : P.incidenceForm v w = ∑ i, a i • ∑ j, b j • P.gridForm (i,j) := by
    apply MvPolynomial.funext
    intro t
    let G := P.contractionForm t
    have hG : G.IsHomogeneous 2 := P.contractionForm_homogeneous t
    have value (x y : Vec k 4) : eval t (P.incidenceForm x y) = eval (pluckerSix x y) G :=
      ((P.incidenceForm_spec x y).2 t).trans (P.contractionForm_value t x y).symm
    have swap (x y : Vec k 4) : eval (pluckerSix y x) G = eval (pluckerSix x y) G := by
      rw [pluckerSix_swap,← neg_one_smul k,hG.eval_smul]; simp
    have weights (x y : Vec k 4) (d : (Fin 4 → Fin 3) → k)
        (rule : ∀ H : Poly k 4, H.IsHomogeneous 2 → eval y H = ∑ i, d i * eval (u i) H) :
        eval (pluckerSix x y) G = ∑ i, d i * eval (pluckerSix x (u i)) G := by
      simpa only [eval_linearPullback,pluckerSlice_apply] using
        rule (linearPullback (pluckerSlice x) G) (homogeneous_linearPullback _ hG)
    simp only [value,map_sum,MvPolynomial.smul_eq_C_mul,map_mul,eval_C]
    rw [swap w v,weights w v a ha]
    apply Finset.sum_congr rfl
    intro i _
    rw [swap (u i) w,weights (u i) w b hb]
    simp only [gridForm,value,u]
  rw [eq]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i,j),rfl⟩))

private theorem line_point (S : Set (Vec (Alg k) 4)) (data : residualConicOnLine F L S) :
    ∃ (z : Vec k 4) (t : Vec k 2), z ∈ L ∧ eval z (P.residualQuadric t) ≠ 0 := by
  obtain ⟨J,Q,u,ij,g,nu,cut,line,_⟩ := data
  obtain ⟨t,_,residual,_⟩ := P.liftResidualEquation J ij u nu Q cut line
  let m := dotProductEquiv k (Fin 3) u
  obtain ⟨x,hx,nx⟩ := ternaryQuadric_nonzero_on_line Q g.1 g.irreducible m ((dotProductEquiv k _).map_ne_zero_iff.mpr nu)
  refine ⟨J.mulVec x,t,line ▸ (show J.mulVec x ∈ (LinearMap.ker m).map J.mulVecLin from ⟨x,hx,rfl⟩),?_⟩
  exact fun zero ↦ nx (residual ▸ (eval_linearPullback J.mulVecLin x _).trans zero)

/-- With one smooth member, the finite coordinate system has dimension
four. Its image is therefore the complete cubic Veronese image. -/
theorem gridForm_span (geo : geoForm 3 F) (S : Set (Vec (Alg k) 4)) (data : residualConicOnLine F L S) :
    Submodule.span k (Set.range P.gridForm) = homogeneousSubmodule (Fin 2) k 3 := by
  classical
  let W := Submodule.span k (Set.range P.gridForm)
  let H := homogeneousSubmodule (Fin 2) k
  obtain ⟨z,t₀,hz,nonzero⟩ := line_point P S data
  let a := eval z (P.quadrics 0)
  let b := eval z (P.quadrics 1)
  let l : Poly k 2 := X 1 * C a - X 0 * C b
  have lv (t : Vec k 2) : eval t l = eval z (P.residualQuadric t) := by simp [l,residualQuadric,a,b]
  have nl : l ≠ 0 := fun zero ↦ nonzero ((lv t₀).symm.trans (zero ▸ map_zero _))
  have normalZ (t : Vec k 2) : dot (P.planeNormal t) z = 0 := by
    have ker := LinearMap.mem_ker.mp (P.kernel.ge hz)
    rw [P.normal_value,show P.normals.mulVec z = 0 from ker]; simp
  have square (f : Poly k 2) (hf : f.IsHomogeneous 1) : f^2*l ∈ W := by
    obtain ⟨u,rfl⟩ := homogeneous_one hf
    obtain ⟨v,hv⟩ := P.surjective u
    have eq : P.incidenceForm v z = (linForm u)^2*l := by
      apply MvPolynomial.funext
      intro t
      rw [(P.incidenceForm_spec v z).2,normalZ,zero_smul,sub_zero,(P.residualQuadric_homogeneous t).eval_smul,
        map_mul,map_pow,lv,P.normal_value,hv]
      simp [linForm,Fin.sum_univ_two,mul_comm]
    exact eq ▸ P.incidenceForm_mem_gridSpan v z
  let M := LinearMap.mulRight k l
  let V := (H 2).map M
  have sub : V ≤ W := by
    apply Submodule.map_le_iff_le_comap.mpr
    rw [show H 2 = (H 1)*(H 1) by simp only [H,← pow_two,homogeneousSubmodule_one_pow]]
    apply Submodule.mul_le.mpr
    intro f hf g hg
    have comb := W.sub_mem (W.sub_mem (square (f+g) ((show f.IsHomogeneous 1 from hf).add hg)) (square f hf)) (square g hg)
    have half := W.smul_mem ((2:k)⁻¹) comb
    change f*g*l ∈ W
    have twice : (f+g)^2*l - f^2*l - g^2*l = (2:k) • (f*g*l) := by
      rw [MvPolynomial.smul_eq_C_mul,map_ofNat]; ring
    rwa [twice,smul_smul,inv_mul_cancel₀ (by norm_num : (2:k) ≠ 0),one_smul] at half
  have inCubic : W ≤ H 3 := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact P.gridForm_homogeneous i)
  let r : Vec k 2 := ![a,b]
  have zr : eval r l = 0 := by simp [r,l,mul_comm]
  have nr : r ≠ 0 := by
    intro h
    have za : a = 0 := congrFun h 0
    have zb : b = 0 := congrFun h 1
    exact nl (by simp [l,za,zb])
  let ι := algebraMap k (Alg k)
  have ne : ι ∘ r ≠ 0 := fun h ↦ nr (funext fun i ↦ ι.injective ((congrFun h i).trans ι.map_zero.symm))
  obtain ⟨i,ni⟩ := P.gridForm_noBasepoint geo (ι ∘ r) ne
  have pos : V < W := lt_of_le_of_ne sub fun eq ↦ by
    have mem : P.gridForm i ∈ V := eq ▸ (Submodule.subset_span (R := k) (Set.mem_range_self i))
    obtain ⟨p,_,h⟩ := mem
    have ev : eval r (P.gridForm i) = 0 := by rw [← h]; change eval r (p*l) = 0; rw [map_mul,zr,mul_zero]
    exact ni ((map_eval ι r _).symm.trans ((congrArg ι ev).trans ι.map_zero))
  have inj : Function.Injective M := fun _ _ h ↦ mul_right_cancel₀ nl h
  have dimV : finrank k V = 3 := by
    rw [show finrank k V = finrank k (H 2) from (Submodule.equivMapOfInjective M inj (H 2)).finrank_eq.symm]
    rw [show H 2 = homogeneousSubmodule (Fin 2) k 2 from rfl,TauCeti.finrank_homogeneousSubmodule_eq_multichoose]
    rw [Fintype.card_fin,Nat.multichoose_eq]; decide
  let : Module.Finite k W := Module.Finite.span_of_finite k (Set.finite_range P.gridForm)
  apply Submodule.eq_of_le_of_finrank_le inCubic
  have lt := Submodule.finrank_lt_finrank_of_lt pos
  have dimH : finrank k (H 3) = 4 := by
    rw [show H 3 = homogeneousSubmodule (Fin 2) k 3 from rfl,TauCeti.finrank_homogeneousSubmodule_eq_multichoose]
    rw [Fintype.card_fin,Nat.multichoose_eq]; decide
  change finrank k (H 3) ≤ finrank k W
  omega

/-- Four actual grid coordinates form a basis, so retaining them can only
decrease projective height. -/
theorem fourGridForms (geo : geoForm 3 F) (S : Set (Vec (Alg k) 4)) (data : residualConicOnLine F L S) :
    ∃ j : Fin 4 → ConicTestGrid, LinearIndependent k (P.gridForm ∘ j) ∧
      Submodule.span k (Set.range (P.gridForm ∘ j)) = homogeneousSubmodule (Fin 2) k 3 := by
  classical
  obtain ⟨B,_,_,cover,ind⟩ := exists_linearIndepOn_extension (linearIndepOn_empty k P.gridForm)
    (Set.empty_subset (Set.univ : Set ConicTestGrid))
  let f (i : B) := P.gridForm i.val
  have full : Submodule.span k (Set.range f) = homogeneousSubmodule (Fin 2) k 3 := by
    rw [← P.gridForm_span geo S data]
    apply le_antisymm (Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨i.val,rfl⟩))
    rw [Submodule.span_le,← Set.image_univ (f := P.gridForm),
      show Set.range f = P.gridForm '' B from (Set.image_eq_range _ _).symm]
    exact cover
  have card : Fintype.card B = 4 := by
    rw [← finrank_span_eq_card (show LinearIndependent k f from ind),full,
      TauCeti.finrank_homogeneousSubmodule_eq_multichoose,Fintype.card_fin,Nat.multichoose_eq]
    decide
  let e : Fin 4 ≃ B := Fintype.equivOfCardEq (by rw [Fintype.card_fin,card])
  refine ⟨fun i ↦ (e i).val,ind.comp e e.injective,?_⟩
  change Submodule.span k (Set.range (f ∘ e)) = _
  exact (congrArg (Submodule.span k) (e.surjective.range_comp f)).trans full

end CubicLinePencil
end DimensionGrowth
