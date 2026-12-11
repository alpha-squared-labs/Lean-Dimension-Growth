/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernarySpecializationPlucker
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernarySpecializationOriginal
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightModels
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricComponentRank
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FixedFamilies.UniqueCubicSpaceHeight
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeights
import TauCeti.NumberTheory.Height.Affine

/-! Uniform Plücker height of every rational codimension-three span
of a maximal geometric singular component. Auxiliary flags and
transverse quadratic forms need only exist over the algebraic closure. -/

public noncomputable section
open Matrix Module MvPolynomial Height
open scoped Classical
namespace DimensionGrowth

private theorem normalFlag_fixedBasis {k : Type} [Field k] [CharZero k] {n r R : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) {A S H : Submodule k (Vec k n)}
    (flag : normalFlag F A S H R) (N : Matrix (Fin n) (Fin r) k)
    (inj : Function.Injective N.mulVecLin) (range : N.mulVecLin.range=S) :
    ∃ (j : Fin n) (y : Vec k n) (Q : Mat k n),flagFrameTests F N Q y j ∧ (Nᵀ * Q * N).rank=R := by
  have width : finrank k S=r := range ▸ (LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun k)
  obtain ⟨j,y,M,Q,tests,full,gram,normal,space⟩ := flagFrame_of_normalFlag_withSpan hom flag width
  have km := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,full,finrank_fin_fun] at km
  have im := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (show finrank k M.mulVecLin.ker=0 by omega))
  have first := flagFrame_gramRank M Q im
  have second := flagFrame_gramRank N Q inj
  rw [space,gram] at first
  rw [range] at second
  refine ⟨j,y,Q,⟨tests.1,tests.2.1,?_,?_⟩,by omega⟩
  · intro i
    have mem : N.col i ∈ N.mulVecLin.range := N.range_mulVecLin ▸ Submodule.subset_span (Set.mem_range_self i)
    change N.col i∈(dotProductEquiv k (Fin n) y).ker
    exact normal ▸ flag.2.1 (range ▸ mem)
  · rw [flagFrame_gradientGrid F hom N y Q,range,←space]
    exact (flagFrame_gradientGrid F hom M y Q).mp tests.2.2.2

private theorem flagChart_minorHeight (K : Type) [Field K] [NumberField K] (n r : ℕ)
    (c : FlagRankChart n r) (p h : Fin r → Fin n) :
    ∃ C A : ℝ,0<C ∧ 0<A ∧ ∀ (t : Vec K (FlagParameters n)) (w : Vec (Alg K) (FlagFrameLength n r+1))
      (v : K), let t' := extendVec (algebraMap K (Alg K)) t
      let F := flagCubicModel (n:=n) t'
      (w∈incidenceFibre (LargeTernaryPlucker.equations c p h) (LargeTernaryPlucker.inequations c) t') →
      w (Fin.last (FlagFrameLength n r))=algebraMap K (Alg K) v →
      F.IsHomogeneous 3 → r+3=n → (∃ d : ℕ, d+4=n ∧ 0<d ∧ affineDim (singularCone F)=d) →
      mulHeight₁ v≤C*mulHeight (Fin.snoc t 1)^A := by
  obtain ⟨C,A,pos,exp,bound⟩ := finiteCoordinateHeight_bound K _ _ (LargeTernaryPlucker.equations c p h) (LargeTernaryPlucker.inequations c)
  refine ⟨C,A,pos,exp,?_⟩
  intro t w v t' F mem value hom ambient ⟨d,e,hd,dim⟩
  have fin := LargeTernaryPlucker.finiteMinor ambient e hd c p h t' hom dim
  have b := bound t (Fin.last (FlagFrameLength n r)) fin K (IsScalarTower.toAlgHom K K (Alg K)) v ⟨w,mem,value⟩
  simpa only [finrank_self,Nat.cast_one,div_one,Real.rpow_one] using b

/-- Every rational codimension-three space which is spanned by a top
geometric singular component has polynomial height in the original
cubic, uniformly even when the component is one of several. -/
theorem maximalSingularQuadricSpan_height (K : Type) [Field K] [NumberField K] (n r : ℕ)
    (ambient : r+3=n) (large : 5≤n) :
    ∃ C A : ℝ,0<C ∧ 0<A ∧ ∀ (F : Poly K n) (S : Submodule K (Vec K n)),
      F.IsHomogeneous 3 → F≠0 → singularCodim F 3 → finrank K S=r →
      baseSpace S∈(Submodule.span (Alg K)) '' {Z | maxSingularComponent (geometric F) Z} →
      planeHeight S≤C*coeffHeight F^A := by
  classical
  let I := FlagRankChart n r × (Fin r → Fin n) × (Fin r → Fin n)
  choose D a pos exp bounds using fun i : I ↦ flagChart_minorHeight K n r i.1 i.2.1 i.2.2
  have upper (g : I → ℝ) (hg : ∀ i,0<g i) : 0<(∑ i,g i)+1 ∧ ∀ i,g i≤(∑ i,g i)+1 := by
    have nn := Finset.sum_nonneg (s:=Finset.univ) fun i _ ↦ (hg i).le
    refine ⟨by linarith,fun i ↦ ?_⟩
    have h := Finset.single_le_sum (s:=Finset.univ) (fun j _ ↦ (hg j).le) (Finset.mem_univ i)
    linarith
  let M₀ := (∑ i,D i)+1
  let A₀ := (∑ i,a i)+1
  let q := Fintype.card (Fin r → Fin n)
  have hm : 0<M₀ := (upper D pos).1
  have ha : 0<A₀ := (upper a exp).1
  refine ⟨M₀^q,A₀*(q+1),pow_pos hm _,mul_pos ha (by positivity),?_⟩
  intro F S hom nz ⟨d,dim,dd⟩ width ⟨Z,top,span⟩
  let ι := algebraMap K (Alg K)
  obtain ⟨V,H,R,high,flag⟩ := singularComponent_normalFlag (hom.map ι) Z top dim (by rw [span,baseSpace_finrank,width];omega)
  rw [span] at flag
  obtain ⟨e,w,space,geom⟩ := subspace_frameChart ambient S width
  obtain ⟨u,t,scale,height⟩ := flagCubicModel_normalized F hom nz
  let t' := extendVec ι t
  let v := extendVec ι w
  let G := flagCubicModel (n:=n) t'
  let b := Units.map ι.toMonoidHom u
  have eq : G=(b:Alg K) • geometric F := by
    rw [show G=map ι (flagCubicModel t) from (flagCubicModel_map ι t).symm,scale]
    simp only [smul_eq_C_mul,map_mul,MvPolynomial.map_C]
    rfl
  have grass := quadricHeight_normalFlag_scale b _ flag
  change normalFlag ((b:Alg K) • geometric F) V (baseSpace S) H R at grass
  rw [←eq] at grass
  have gh : G.IsHomogeneous 3 := by rw [eq,smul_eq_C_mul];exact (hom.map ι).C_mul _
  have dimG : affineDim (singularCone G)=d := by
    have same : singularCone G=singularCone (geometric F) := by ext x; simp [singularCone,eq,smul_eq_C_mul,b.ne_zero]
    rwa [same]
  let N := (containedSpaceFrame e v)ᵀ
  have linear : N.mulVecLin=chartSectionMap e v := LinearMap.ext fun x ↦ (mulVec_transpose _ _).trans (containedSpaceFrame_value e v x)
  have onto : N.mulVecLin.range=baseSpace S := linear ▸ SetLike.coe_injective ((chartSectionMap_range e v).trans geom.symm)
  have inject : Function.Injective N.mulVecLin := linear ▸ chartSectionMap_injective e v
  obtain ⟨j,y,Q,test,gr⟩ := normalFlag_fixedBasis gh grass N inject onto
  have nr : N.rank=r := by rw [←finrank_range_mulVecLin,onto,baseSpace_finrank,width]
  obtain ⟨p₀,h₀,minor⟩ := (flagFrame_rank_iff_minor N r).mp nr.ge
  obtain ⟨p₁,h₁,cross⟩ := (flagFrame_rank_iff_minor (Nᵀ*Q*N) 3).mp (gr ▸ high)
  let c : FlagRankChart n r := (j,(p₀,h₀),(p₁,h₁))
  let p (i : Fin r) := e (.inl i)
  have pivot : LargeTernaryPlucker.pivot p N := by
    intro i j
    change (containedSpaceFrame e v) j (e (.inl i))=(1 : Mat (Alg K) r) i j
    simp [containedSpaceFrame,Matrix.one_apply,eq_comm]
  let z := flagFrameTuple y N Q
  obtain ⟨ys,ms,qs⟩ := flagFrameTuple_read y N Q
  have hp : 0≤coeffHeight F := (mulHeight_pos _).le
  have one : 1≤coeffHeight F := one_le_mulHeight _
  have each (h : Fin r → Fin n) : mulHeight₁ (rowMinor (containedSpaceFrame e w) h)≤M₀*coeffHeight F^A₀ := by
    let idx : I := (c,p,h)
    let l := rowMinor (containedSpaceFrame e w) h
    let point : Vec (Alg K) (FlagFrameLength n r+1) := Fin.snoc z (ι l)
    have val : rowMinor Nᵀ h=ι l := by
      rw [show Nᵀ=containedSpaceFrame e v from rfl,
        show containedSpaceFrame e v=(containedSpaceFrame e w).map ι from (containedSpaceFrame_map ..).symm,rowMinor_map]
    have member : point∈incidenceFibre (LargeTernaryPlucker.equations c p h) (LargeTernaryPlucker.inequations c) t' := by
      apply (LargeTernaryPlucker.incidence c p h t' point).mpr
      simp only [point,Fin.init_snoc,Fin.snoc_last,z,flagRankValue,ms,qs,ys]
      exact ⟨val.symm,pivot,test,mul_ne_zero minor cross⟩
    have cap := bounds idx t point l member (Fin.snoc_last ..) gh ambient ⟨d,by omega,by omega,dimG⟩
    exact cap.trans (mul_le_mul ((upper D pos).2 idx) ((Real.rpow_le_rpow (mulHeight_pos _).le height (exp idx).le).trans
      (Real.rpow_le_rpow_of_exponent_le one ((upper a exp).2 idx))) (Real.rpow_nonneg (mulHeight_pos _).le _) hm.le)
  rw [space,containedSpaceFrame_height]
  calc
    _ ≤ ∏ h,mulHeight₁ (rowMinor (containedSpaceFrame e w) h) :=
      (mulHeight_le_mulHeightAff _).trans (mulHeightAff_le_prod_mulHeight₁ _)
    _ ≤ ∏ _ : Fin r → Fin n,M₀*coeffHeight F^A₀ :=
      Finset.prod_le_prod₀ (fun _ _ ↦ (mulHeight₁_pos _).le) (fun h _ ↦ each h)
    _ = M₀^q*coeffHeight F^(A₀*q) := by rw [Finset.prod_const,Finset.card_univ,mul_pow,Real.rpow_mul_natCast hp]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one (by nlinarith)) (pow_nonneg hm.le _)

end DimensionGrowth
