/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldPencilHighRoots
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.IndependentRadicalPolars

/-! Directions in the common radical have binary polar equations. Their
Hessian columns on a fixed normal fibre are constant, even away from
the cubic. Thus two independent active common directions are incompatible
with the rank-six bound as soon as every normal quadric has rank at least three. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.Pencil

variable {k : Type} [Field k] [CharZero k] {m n : ℕ} (P : Pencil k m) {F : Poly k n}

theorem commonRadical_tangentKernel (hom : F.IsHomogeneous 3)
    (R : Vec k n →ₗ[k] (Vec k m × Vec k 2)) (values : P.evaluationInFrame F R)
    (J : (Vec k m × Vec k 2) →ₗ[k] Vec k n) (right : ∀ z,R (J z)=z)
    {a : Vec k m} (ha : a∈P.commonRadical) (w : Vec k m) :
    hessian F (J (a,0)) *ᵥ J (w,0)=0 := by
  have all (t : Vec k 2) : (P.matrix t) *ᵥ a=0 :=
    (show P.commonRadical≤(P.matrix t).mulVecLin.ker from iInf_le _ _) ha
  funext i
  let z : Vec k n := Pi.single i 1
  have eq := P.tangentLift_pair hom R values J right z w a
  rw [all,dotProduct_zero,mul_zero] at eq
  have swap : z ⬝ᵥ hessian F (J (a,0)) *ᵥ J (w,0)=0 := by
    rw [cubicHessian_mul_swap hom,cubicHessian_triple_swap hom];exact eq
  simpa [z] using swap

theorem commonRadical_fibreColumn (hom : F.IsHomogeneous 3)
    (R : Vec k n →ₗ[k] (Vec k m × Vec k 2)) (values : P.evaluationInFrame F R)
    (J : (Vec k m × Vec k 2) →ₗ[k] Vec k n) (right : ∀ z,R (J z)=z)
    {a : Vec k m} (ha : a∈P.commonRadical) (w : Vec k m) (t : Vec k 2) :
    hessian F (J (w,t)) *ᵥ J (a,0)=hessian F (J (0,t)) *ᵥ J (a,0) := by
  rw [cubicHessian_mul_swap hom (J (w,t)),cubicHessian_mul_swap hom (J (0,t))]
  have eq : J (w,t)=J (w,0)+J (0,t) := by rw [←map_add];congr 1;ext <;> simp
  rw [eq,mulVec_add,P.commonRadical_tangentKernel hom R values J right ha,zero_add]

theorem commonRadical_fibrePolar (hom : F.IsHomogeneous 3)
    (R : Vec k n →ₗ[k] (Vec k m × Vec k 2)) (values : P.evaluationInFrame F R)
    (J : (Vec k m × Vec k 2) →ₗ[k] Vec k n) (right : ∀ z,R (J z)=z)
    {a : Vec k m} (ha : a∈P.commonRadical) (w : Vec k m) (t : Vec k 2) :
    eval (J (w,t)) (polar F (J (a,0)))=eval (J (0,t)) (polar F (J (a,0))) := by
  let H := hessian F (J (a,0))
  have diag (y : Vec k n) : y ⬝ᵥ H *ᵥ y=2*eval y (polar F (J (a,0))) := by
    rw [show H=cubicHessianMap F (J (a,0)) from (cubicHessianMap_apply hom _).symm]
    exact (quadricHessian_spec (cubicPolar_homogeneous hom _)).2.2 y
  apply mul_left_cancel₀ (by norm_num : (2:k)≠0)
  rw [←diag,←diag]
  have eq : J (w,t)=J (w,0)+J (0,t) := by rw [←map_add];congr 1;ext <;> simp
  have dead : H *ᵥ J (w,0)=0 := P.commonRadical_tangentKernel hom R values J right ha w
  rw [eq,mulVec_add,dead,zero_add,add_dotProduct,(hessian_isSymm F _).dotProduct_mulVec_comm (x:=J (w,0)),
    dead,dotProduct_zero,zero_add]

/-- Under the small Gauss bound at most one common-radical direction
survives modulo the full vertex of the original sevenfold. -/
theorem sevenfold_commonActiveDimension [IsAlgClosed k] (P : Pencil k 7) {F : Poly k 9} (hom : F.IsHomogeneous 3)
    (on : ∀ z,eval z F=0 → (hessian F z).rank≤6) (model : P.hasModel F) (minimum : P.minRank 3) :
    effective F+finrank k P.commonRadical≤10 := by
  by_contra! high
  obtain ⟨R,onto,values⟩ := model
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_prod] : finrank k (Vec k 9)=finrank k (Vec k 7 × Vec k 2))).mpr onto
  let E := LinearEquiv.ofBijective R ⟨inj,onto⟩
  let J := E.symm.toLinearMap
  have right (v) : R (J v)=v := E.apply_symm_apply v
  let L := J.comp (LinearMap.inl k (Vec k 7) (Vec k 2))
  have linj : Function.Injective L := fun u v eq ↦ congrArg Prod.fst (E.symm.injective eq)
  let A := P.commonRadical.map L
  have size : finrank k A=finrank k P.commonRadical := (Submodule.equivMapOfInjective L linj _).finrank_eq.symm
  obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,ind⟩ := radicalPolars_independent F A (by rw [size];omega)
  obtain ⟨p,_,diff⟩ := quadraticPair_independentGradients (cubicPolar_homogeneous hom _) (cubicPolar_homogeneous hom _)
    ind (P:=polar F (L b)) (L:=1) one_ne_zero
  let t := (R p).2
  have rep : J ((R p).1,t)=p := E.symm_apply_apply p
  have grad (u : Vec k 9) : gradientAt (polar F u) p=hessian F p *ᵥ u := by
    rw [cubicHessian_mul_swap hom,←cubicHessianMap_apply hom]
    ext i
    rw [show gradientAt (polar F u) p i=eval p (pderiv i (polar F u)) from rfl,
      (quadricHessian_spec (cubicPolar_homogeneous hom u)).2.1];simp [linForm,Matrix.mulVec,dotProduct];rfl
  rw [grad,grad] at diff
  have col (u : Vec k 7) (hu : u∈P.commonRadical) : hessian F p *ᵥ L u=hessian F (J (0,t)) *ᵥ L u :=
    rep ▸ P.commonRadical_fibreColumn hom R values J right hu (R p).1 t
  have nt : t≠0 := by
    intro zero
    have cancel := col b hb
    rw [zero,show J (0,0)=0 from J.map_zero,←cubicHessianMap_apply hom 0,map_zero,zero_mulVec] at cancel
    exact (linearIndependent_fin2.mp diff).1 cancel
  obtain ⟨x,root,_⟩ := affineQuadric_linearLevels (P.matrix t) ((P.sym₀.smul _).add (P.sym₁.smul _))
    (minimum t nt) (fun i ↦ eval t (P.b i)) (eval t P.C) 0 0
  let z := J (x,t)
  have rz : R z=(x,t) := right _
  have Fz : eval z F=0 := by rw [values,rz];exact root
  let U := (P.matrix t).mulVecLin.ker.map L
  have transfer (u : Vec k 7) (hu : u∈P.commonRadical) : hessian F p *ᵥ L u=hessian F z *ᵥ L u :=
    (col u hu).trans (P.commonRadical_fibreColumn hom R values J right hu x t).symm
  rw [transfer a ha,transfer b hb] at diff
  have member (u : Vec k 7) (hu : u∈P.commonRadical) : hessian F z *ᵥ L u∈U.map (hessian F z).mulVecLin :=
    Submodule.mem_map_of_mem (Submodule.mem_map_of_mem
      ((show P.commonRadical≤(P.matrix t).mulVecLin.ker from iInf_le _ t) hu))
  have sub : Submodule.span k (Set.range ![hessian F z *ᵥ L a,hessian F z *ᵥ L b])≤U.map (hessian F z).mulVecLin := by
    apply Submodule.span_le.mpr
    rintro v ⟨i,rfl⟩
    fin_cases i
    · exact member a ha
    · exact member b hb
  have two := Submodule.finrank_mono sub
  rw [finrank_span_eq_card diff,Fintype.card_fin] at two
  have bound := (P.model_radicalHessianRank hom R values L (fun w ↦ right (w,0)) z).trans (on z Fz)
  rw [rz] at bound
  have limit : (P.matrix t).rank+2*finrank k (U.map (hessian F z).mulVecLin)≤6 := bound
  have three := minimum t nt
  omega

end DimensionGrowth.Pencil
