/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineMarkedGradient
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilTangentRadical
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceSplitPolar
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineMarkedGradient
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFiniteFibreGeometry
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPolarImages
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilRadicalTrace
import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveDoubleLine
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! A rank-two polar pencil either supplies an invariant hyperplane or
has a binary trace on every split maximal member. Each contained
codimension-two trace detects both transverse directions. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem singularLowPolar_markedSection {k : Type} [Field k] [CharZero k] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (P : Submodule k (Vec k n)) (sing : (P:Set _)⊆singularCone F) (p : Vec k n)
    (point : ∀ h∈P,eval p (polar F h)=0) (active : ∃ h∈P,hessian F p *ᵥ h≠0)
    (low : ∀ h∈P,(hessian F h).rank≤2) : ∃ T,invariantSection F T P := by
  let H := (cubicHessianMap F).comp P.subtype
  let D := (hessian F p).mulVecLin.comp P.subtype
  let A := (dotProductEquiv k (Fin n)).toLinearMap.comp D
  have hv (h : P) : H h=hessian F h.val := cubicHessianMap_apply hom _
  have eqA (h : P) : A h=(H h).toBilin' p := by
    apply LinearMap.ext
    intro x
    change ((hessian F p)*ᵥh.val) ⬝ᵥ x=_
    rw [Matrix.toBilin'_apply',hv,cubicHessian_mul_swap hom p h.val,dotProduct_comm,
      (hessian_isSymm F h.val).dotProduct_mulVec_comm]
  have qval (h : P) (x : Vec k n) : (H h).toBilin' x x=2*eval x (polar F h.val) := by
    rw [Matrix.toBilin'_apply']
    exact (quadricHessian_spec (cubicPolar_homogeneous hom h.val)).2.2 x
  have zero (h : P) : (H h).toBilin' p p=0 := (qval h p).trans (by
    rw [show eval p (polar F h.val)=0 from point _ h.property,mul_zero])
  have hs (h : P) : (H h).IsSymm := (hv h).symm ▸ hessian_isSymm F h.val
  have hr (h : P) : (H h).rank≤2 := (hv h).symm ▸ low _ h.property
  have rad (h : P) (s : Vec k n) (hs : s∈P) : A h s=0 := by
    have z (y) (hy : y∈P) : gradientAt F y=0 := funext (sing hy).2
    have van := cubicGradient_add hom h.val s
    rw [z _ (P.add_mem h.property hs),z _ h.property,z _ hs,zero_add,add_zero] at van
    rw [eqA,Matrix.toBilin'_apply',hv,←van,dotProduct_zero]
  suffices factors : ∃ m : Module.Dual k (Vec k n),m≠0 ∧ P≤m.ker ∧ ∀ h : P,∀ x,m x=0 → (H h).toBilin' x x=0 by
    obtain ⟨m,nz,ker,van⟩ := factors
    have cod := (Module.Dual.finrank_ker_add_one_of_ne_zero nz).trans (finrank_fin_fun k)
    have within := ker
    refine ⟨m.ker,cod,within,fun x hx h hh ↦ (sectionVertex_invariant F m.ker cod).2.2 x hx h ⟨within hh,?_⟩⟩
    intro w hw
    have test := van ⟨h,hh⟩ w hw
    rw [qval] at test
    simpa using test
  by_cases two : 2≤finrank k A.range
  · obtain ⟨a,b,ind⟩ := independentImages A two
    have lin : LinearIndependent k ![(H a).toBilin' p,(H b).toBilin' p] := by rwa [←eqA,←eqA]
    obtain ⟨m,mp,fit⟩ := fiveSingleLineFinite_commonFactor H p hs hr zero a b lin
    have factor (h : P) (x : Vec k n) : 2*eval x (polar F h.val)=A h x*m x :=
      (qval h x).symm.trans ((fit h x).trans (by rw [eqA]))
    have an : A a≠0 := ind.ne_zero 0
    obtain ⟨y,active⟩ := (LinearMap.surjective_iff_ne_zero.mpr an) 1
    refine ⟨m,fun z ↦ (two_ne_zero : (2:k)≠0) (mp.symm.trans (DFunLike.congr_fun z p)),?_,fun h x hx ↦ ?_⟩
    · intro s h
      have sum := factor a (y+s)
      rw [singularSpace_radicalPolarShift hom P sing a.property h,factor,map_add,map_add,rad _ _ h,add_zero,active,one_mul,one_mul] at sum
      exact show m s=0 by linear_combination -sum
    · rw [fit,hx,mul_zero]
  obtain ⟨v,hv,nv⟩ := active
  let a : P := ⟨v,hv⟩
  have live : A a≠0 := by
    intro z
    apply nv
    exact (dotProductEquiv k (Fin n)).map_eq_zero_iff.mp z
  have one : finrank k A.range=1 := by
    by_contra! ne
    have bot := Submodule.finrank_eq_zero.mp (show finrank k A.range=0 by omega)
    exact live (show A a=0 from (LinearMap.range_eq_bot.mp bot) ▸ rfl)
  exact ⟨A a,live,fun s hs ↦ rad a s hs,vanishesOnGradientKernel H p A eqA hs hr zero one a live⟩

/-- If the cubic vanishes on a codimension-two space, the two
transverse quadratic derivatives are independent under singular
codimension three. A dependence produces a double hyperplane section. -/
theorem singularCodimThree_detectsTransversals {K : Type} [Field K] [CharZero K] {n : ℕ} {F : Poly K n}
    (geo : geoForm 3 F) (cod : singularCodim F 3) (W : Submodule K (Vec K n)) (dim : finrank K W+2=n)
    (van : ∀ x∈W,eval x F=0) : ∀ v∉W,∃ x∈W,eval x (polar F v)≠0 := by
  intro v off
  by_contra! no
  let k := Alg K
  let ι := algebraMap K (Alg K)
  let U := baseSpace W
  let z := extendVec ι v
  let P := geometric F
  have nz : z∉U := fun h ↦ off ((planeFieldPoints_extension (L:=Alg K) W) ▸ (show v∈planeFieldPoints K (baseSpace W) from h))
  have hom : P.IsHomogeneous 3 := geo.1.map ι
  have base := baseSpace_vanishesOn W F van
  have zv := baseSpace_vanishesOn W (polar F v) no
  have mapPolar : geometric (polar F v)=polar P z := by
    simp only [P,z,ι,geometric,polar,smul_eq_C_mul,map_sum,map_mul,MvPolynomial.map_C,pderiv_map];rfl
  rw [mapPolar] at zv
  obtain ⟨f,nf,ker⟩ := U.exists_le_ker_of_notMem nz
  let l := (f z)⁻¹ • f
  have lz : l z=1 := inv_mul_cancel₀ nf
  let g := dotProductEquiv k _ (gradientAt P z)
  let H := U ⊔ k ∙ z
  have dimH : finrank k H+1=n := by
    rw [Submodule.finrank_sup_span_singleton nz,baseSpace_finrank];omega
  have shape : geometricDoublePlaneSection F := by
    refine ⟨H,l,g+(eval z P-g z) • l,dimH,?_⟩
    intro x hx
    obtain ⟨y,hy,u,hu,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hu
    have ly : l y=0 := by change (f z)⁻¹*f y=0;rw [show f y=0 from ker hy,mul_zero]
    have atz := zv y hy
    rw [eval_polar_eq_dot_gradient] at atz
    change z ⬝ᵥ gradientAt P y=0 at atz
    have add := cubic_add_polars hom y (t • z)
    change eval (y+t • z) P=eval y P+eval (t • z) P+eval y (polar P (t • z))+eval (t • z) (polar P y) at add
    rw [show eval y P=0 from base y hy,hom.eval_smul,eval_polar_eq_dot_gradient,eval_polar_eq_dot_gradient,cubicGradient_smul hom] at add
    change eval (y+t • z) P=0+t^3*eval z P+(t • z) ⬝ᵥ gradientAt P y+y ⬝ᵥ (t^2 • gradientAt P z) at add
    rw [smul_dotProduct,smul_eq_mul,atz,mul_zero,dotProduct_smul,smul_eq_mul,dotProduct_comm y] at add
    change eval (y+t • z) P=(l (y+t • z))^2*(g (y+t • z)+(eval z P-g z)*l (y+t • z))
    rw [add,map_add,map_add,map_smul,map_smul,ly,lz]
    change 0+t^3*eval z P+0+t^2*g y=(0+t*1)^2*(g y+t*g z+(eval z P-g z)*(0+t*1));ring
  rcases geometricDoublePlaneSection_codimension geo shape with ⟨r,hr,dr⟩|⟨r,hr,dr⟩ <;>
    obtain ⟨s,hs,ds⟩ := cod <;> have eq : r=s := by exact_mod_cast hr.symm.trans hs
  all_goals omega

/-- On the intersection of the two factors all polar outputs vanish.
A surviving marked gradient gives an invariant section of the original
cubic. Otherwise the entire singular space lies in the tangent radical. -/
theorem smallRankSplit_traceAlternative {K : Type} [Field K] [CharZero K] {n : ℕ} {F : Poly K n}
    (hom : F.IsHomogeneous 3) (A : Submodule K (Vec K n)) (sing : (A:Set _)⊆singularCone F)
    (low : ∀ h∈A,effective (polar F h)≤2) {h : Vec K n} (hh : h∈A) (high : 2≤effective (polar F h))
    (a b : Vec K n) (na : a≠0) (nb : b≠0) (factor : polar F h=linForm a*linForm b)
    (different : (dotProductEquiv K _ a).ker≠(dotProductEquiv K _ b).ker) :
    let W := (dotProductEquiv K _ a).ker ⊓ (dotProductEquiv K _ b).ker
    finrank K W+2=n ∧ ((∃ H,invariantSection F H A) ∨ A≤pencilTangentRadical F W) := by
  intro W
  let J := (dotProductEquiv K _ a).ker
  let H := (dotProductEquiv K _ b).ker
  have dim (v : Vec K n) (nn : v≠0) : finrank K (dotProductEquiv K _ v).ker+1=n :=
    (Module.Dual.finrank_ker_add_one_of_ne_zero ((dotProductEquiv K _).map_ne_zero_iff.mpr nn)).trans (finrank_fin_fun K)
  have da := dim a na
  have db := dim b nb
  change finrank K J+1=n at da
  change finrank K H+1=n at db
  have strict : W<J := lt_of_le_of_ne inf_le_left (fun eq ↦ different (Submodule.eq_of_le_of_finrank_eq
    (show J≤H from eq ▸ (show W≤H from inf_le_right)) (by omega : finrank K J=finrank K H)))
  have sub := Submodule.finrank_lt_finrank_of_lt strict
  have dims := Submodule.finrank_sup_add_finrank_inf_eq J H
  have top := (J ⊔ H).finrank_le.trans_eq (finrank_fin_fun K)
  change finrank K ↥(J ⊔ H : Submodule K (Vec K n))+finrank K W=finrank K J+finrank K H at dims
  have numeric {j h w t n : ℕ} (a : j+1=n) (b : h+1=n) (c : w<j) (d : t≤n) (e : t+w=j+h) : w+2=n := by omega
  refine ⟨numeric da db sub top dims,?_⟩
  by_cases invariant : ∃ T,invariantSection F T A
  · exact Or.inl invariant
  right
  intro v hv
  have inW : v∈W := splitPolar_radicalInFactors hom A sing hh a b na nb factor v hv
  refine (mem_pencilTangentRadical ..).mpr ⟨inW,?_⟩
  intro p hp
  by_contra marked
  apply invariant
  refine singularLowPolar_markedSection hom A sing p ?_ ⟨v,hv,marked⟩ ?_
  · intro u hu
    let D := Fintype.linearCombination K (fun i ↦ pderiv i F)
    have eq (t : K) : polar F h+t • polar F u=polar F (h+t • u) := by
      change D h+t • D u=D (h+t • u);rw [map_add,map_smul]
    exact maximalSplitQuadric_commonBoundary (cubicPolar_homogeneous hom h) (cubicPolar_homogeneous hom u)
      a b factor (fun t ↦ eq t ▸ (low _ (A.add_mem hh (A.smul_mem t hu))).trans high) hp.1 hp.2
  · intro u hu
    rw [←cubicHessianMap_apply hom]
    exact (quadricHessian_rank_effective (cubicPolar_homogeneous hom u)).le.trans (low u hu)

end DimensionGrowth
