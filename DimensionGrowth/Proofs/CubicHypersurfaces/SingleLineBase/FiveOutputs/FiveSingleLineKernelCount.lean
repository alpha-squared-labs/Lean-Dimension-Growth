/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.TwoPointTernaryPolarFactors
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveKernelCount
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareLargeDifferences
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputOriginalHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent

/-! Original-box counting for a singular four-normal kernel whose polars
depend on three coordinates and vanish along a common axis. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- The four-, three- and two-codimensional spaces are all defined over
the original field. The last two assertions describe the ternary polars
without a chosen coordinate presentation of the cubic. -/
structure SingleLinePolarFlag {k : Type} [Field k] {n : ℕ} (F : Poly k n)
    (S R T : Submodule k (Vec k n)) : Prop where
  kernelDim : finrank k S+4=n
  radicalDim : finrank k R+3=n
  axisDim : finrank k T+2=n
  kernel_le : S≤R
  radical_le : R≤T
  singular : (S : Set _)⊆singularCone F
  shift : ∀ h∈S, ∀ u∈R, ∀ x, eval (x+u) (polar F h)=eval x (polar F h)
  vanishes : ∀ h∈S, ∀ x∈T, eval x (polar F h)=0

private theorem SingleLinePolarFlag.degenerateFibre {k : Type} [Field k] [CharZero k]
    {n : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3) (eff : effective F=9)
    {S R T : Submodule k (Vec k n)} (flag : SingleLinePolarFlag F S R T)
    {p : Vec k n} (off : p∉T) (V : Submodule k (Vec k n)) (sub : V≤S)
    (low : ∀ h∈V,(hessian F h).rank≤2) (atPoint : ∀ h∈V,eval p (polar F h)=0) :
    finrank k V+6≤n ∧ ∃ H,invariantSection F H V := by
  have dimR := flag.radicalDim
  have dimT := flag.axisDim
  obtain ⟨m,z,hm,zm,cut⟩ := relativeHyperplane_equation flag.radical_le (by omega)
  obtain ⟨N,first,last,_,spanAll⟩ := cubeAxis_transverseFrame T z off hm zm dimT
  rw [cut] at spanAll
  let A := N.toMatrix'
  let g : V →ₗ[k] Mat k 3 := {
    toFun := fun h ↦ Aᵀ*(cubicHessianMap F h.val*A)
    map_add' := fun _ _ ↦ by simp [Matrix.mul_add,Matrix.add_mul]
    map_smul' := fun _ _ ↦ by simp [Matrix.mul_smul,Matrix.smul_mul] }
  have value (h : V) (t : Vec k 3) : t ⬝ᵥ (g h*ᵥt)=2*eval (N t) (polar F h.val) := by
    change t ⬝ᵥ (Aᵀ*(cubicHessianMap F h.val*A)) *ᵥ t=_
    rw [←mulVec_mulVec,←mulVec_mulVec,Matrix.dotProduct_mulVec,vecMul_transpose,
      show A*ᵥt=N t from N.toMatrix'_mulVec t]
    exact (quadricHessian_spec (cubicPolar_homogeneous hom h.val)).2.2 (N t)
  have sym (M) (mem : M∈g.range) : M.IsSymm := by
    obtain ⟨h,rfl⟩ := mem
    change (Aᵀ*(cubicHessianMap F h.val*A))ᵀ=Aᵀ*(cubicHessianMap F h.val*A)
    simp [Matrix.transpose_mul,cubicHessianMap_apply hom,(hessian_isSymm F h.val).eq,Matrix.mul_assoc]
  have ends (M) (mem : M∈g.range) : M 0 0=0 ∧ M 2 2=0 := by
    obtain ⟨h,rfl⟩ := mem
    exact ⟨by simpa [first,atPoint _ h.property] using value h (Pi.single 0 1),
      by simpa [last,flag.vanishes _ (sub h.property) m hm] using value h (Pi.single 2 1)⟩
  have det (M) (mem : M∈g.range) : M.det=0 := by
    obtain ⟨h,rfl⟩ := mem
    by_contra nz
    have full := Matrix.rank_of_isUnit (g h) (((g h).isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr nz))
    have cap : (g h).rank≤(hessian F h.val).rank := by
      change (Aᵀ*(cubicHessianMap F h.val*A)).rank≤_
      rw [cubicHessianMap_apply hom]
      exact (rank_mul_le_right ..).trans (rank_mul_le_left ..)
    have hr := low _ h.property
    simp only [Fintype.card_fin] at full
    omega
  obtain ⟨dim,ell,nz,factor⟩ := twoPoint_singularTernary_factor g.range sym ends det
  have vertex (h : g.ker) : h.val.val∈kernelSpace F := by
    apply Submodule.subset_span
    change polar F h.val.val=0
    apply MvPolynomial.funext
    intro x
    obtain ⟨u,hu,t,rfl⟩ := spanAll x
    rw [flag.shift _ (sub h.val.property) u hu]
    have test := value h.val t
    rw [show g h.val=0 from h.property,zero_mulVec,dotProduct_zero] at test
    simpa using test.symm
  let embed : g.ker →ₗ[k] kernelSpace F := (V.subtype.comp g.ker.subtype).codRestrict _ vertex
  have ker := LinearMap.finrank_le_finrank_of_injective (f:=embed)
    (fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (fun a : kernelSpace F ↦ a.val) h)))
  have total := g.finrank_range_add_finrank_ker
  have full : effective F + finrank k (kernelSpace F)=n := by
    rw [kernelSpace,(vertex_kernel_rank F).1,Submodule.span_eq]
    exact (vertex_kernel_rank F).2
  refine ⟨by omega,?_⟩
  let Q := R.mkQ.comp N
  have onto : Function.Surjective Q := by
    intro y
    obtain ⟨w,rfl⟩ := R.mkQ_surjective y
    obtain ⟨u,hu,t,rfl⟩ := spanAll w
    refine ⟨t,?_⟩
    rw [map_add,show R.mkQ u=0 from (Submodule.Quotient.mk_eq_zero R).mpr hu,add_zero]
    rfl
  have dims := R.finrank_quotient_add_finrank
  rw [finrank_fin_fun] at dims
  have eq : finrank k (Vec k 3) = finrank k (Vec k n ⧸ R) := by rw [finrank_fin_fun];omega
  let E := LinearEquiv.ofBijective Q ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr onto,onto⟩
  let a := ell.comp (E.symm.toLinearMap.comp R.mkQ)
  have av (t) : a (N t)=ell t := congrArg ell (E.symm_apply_apply t)
  have an : a≠0 := fun hz ↦ nz (LinearMap.ext fun t ↦ (av t).symm.trans (DFunLike.congr_fun hz _))
  have kill (u) (hu : u∈R) : a u=0 := by
    change ell (E.symm (R.mkQ u))=0
    rw [show R.mkQ u=0 from (Submodule.Quotient.mk_eq_zero R).mpr hu,map_zero,map_zero]
  have coda := (Module.Dual.finrank_ker_add_one_of_ne_zero an).trans (finrank_fin_fun k)
  have incl : V≤a.ker := fun h hh ↦ kill h (flag.kernel_le (sub hh))
  refine ⟨a.ker,coda,incl,fun x hx h hh ↦ (sectionVertex_invariant F a.ker coda).2.2 x hx h ⟨incl hh,?_⟩⟩
  intro w hw
  obtain ⟨u,hu,t,rfl⟩ := spanAll w
  have van : ell t=0 := by simpa only [LinearMap.mem_ker,map_add,kill u hu,add_zero,av] using hw
  rw [flag.shift _ (sub hh) u hu]
  have test := (value ⟨h,hh⟩ t).symm.trans (factor _ (g.mem_range_self ⟨h,hh⟩) t van)
  simpa using test

theorem SingleLinePolarFlag.kernelFibres {k : Type} [Field k] [CharZero k]
    {n : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3) (eff : effective F=9)
    {S R T : Submodule k (Vec k n)} (flag : SingleLinePolarFlag F S R T) :
    ∃ H,SingularKernelFibres F S H 4 := by
  have proper : T≠⊤ := fun eq ↦ by have h := flag.axisDim;rw [eq,finrank_top,finrank_fin_fun] at h;omega
  obtain ⟨a,na,contains⟩ := T.exists_le_ker_of_lt_top proper.lt_top
  refine ⟨a.ker,⟨flag.kernelDim,(Module.Dual.finrank_ker_add_one_of_ne_zero na).trans (finrank_fin_fun k),flag.singular,?_⟩⟩
  intro Z zeros p hp off P low
  have sub : P≤S := Submodule.span_le.mpr (by
    rintro _ ⟨x,⟨_,eq⟩,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero S).mp ((map_sub S.mkQ x p).trans (sub_eq_zero.mpr eq)))
  let D := Fintype.linearCombination k fun i ↦ pderiv i F
  let ev := (aeval (R:=k) p).toLinearMap.comp D
  have point : P≤ev.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,mem,rfl⟩
    have d : x-p∈P := Submodule.subset_span ⟨x,mem,rfl⟩
    exact smallRadical_actualPolar hom (zeros x mem.1) (zeros p hp) (flag.singular (sub d))
  exact flag.degenerateFibre hom eff (fun h ↦ off (contains h)) P sub low (fun h hh ↦ point hh)

/-- A four-normal rational kernel of height at most a fixed multiple
of B^((n-6)/2) gives the uniform number-field count in the original box.
Both the common axis and the cubic residual may vary. -/
theorem fiveSingleLine_smallKernel_zeroBox (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n)
    (A ε : ℝ) (one : 1≤A) (ep : 0<ε) :
    ∃ C>(0:ℝ),∀ (F : Poly K n) (S R T : Submodule K (Vec K n)) (B : ℝ),
      geoForm 3 F → ¬singularCodim F 1 → effective F=9 → 2≤B →
      coeffHeight F≤B → shortFree F B → SingleLinePolarFlag F S R T →
      planeHeight S≤A*B^(((n:ℝ)-6)/2) → CardBound (zeroBox F B) (C*B^((n:ℝ)-2+ε)) := by
  obtain ⟨C,cp,count⟩ := SingularKernelFibres.zeroBox_count K n 4 hn A ε one ep
  refine ⟨C,cp,?_⟩
  intro F S R T B geo normal eff big coeff short flag height
  obtain ⟨H,fibres⟩ := flag.kernelFibres geo.1 eff
  exact count F S H B geo normal big coeff short fibres
    (by rwa [show ((n:ℝ)+2)/2-(4:ℕ)=((n:ℝ)-6)/2 by push_cast;ring])

/-- The corresponding projective estimate uses the original kernel
height and allows every coefficient height. -/
theorem fiveSingleLine_smallKernel_shortFree (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n)
    (A : ℝ) (one : 1≤A) : ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦ effective F=9 ∧
      (∃ S R T, SingleLinePolarFlag F S R T ∧ planeHeight S≤A*B^(((n:ℝ)-6)/2)) ∧ shortFree F (M*B)) := by
  obtain ⟨M,hm,project⟩ := SingularKernelFibres.smallKernel_shortFree K n 4 hn (by omega) A one
  refine ⟨M,hm,project.monoFamily ?_⟩
  rintro F B geo ⟨eff,⟨S,R,T,flag,height⟩,short⟩
  obtain ⟨H,fibres⟩ := flag.kernelFibres geo.1 eff
  exact ⟨⟨S,H,fibres,by rwa [show ((n:ℝ)+2)/2-(4:ℕ)=((n:ℝ)-6)/2 by push_cast;ring]⟩,short⟩

end DimensionGrowth
