/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineMarkedGradient
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineSmallSpaceProjective
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.FourNormalPolarClasses
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockOppositeNonvertex
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalDifferences
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreFreeFactors
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineSingularPlanes
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import Mathlib.Algebra.MvPolynomial.Funext

/-! A singular space of codimension four in the original cubic may have
height up to B^((n−6)/2). Zero marked gradients lie in a Hessian kernel
of dimension at most one modulo the true vertex. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

private theorem hessianKernel_directionalRank {k : Type} [Field k] [CharZero k] {n : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) (eff : effective F≤9) (p : Vec k n)
    (high : 8≤(hessian F p).rank) : directionalRank F (hessian F p).mulVecLin.ker≤1 := by
  let U := (hessian F p).mulVecLin.ker
  have sub : kernelSpace F≤U := by
    rw [kernelSpace,(vertex_kernel_rank F).1,Submodule.span_eq,←cubicHessianMap_ker hom]
    intro v hv
    have zero : cubicHessianMap F v=0 := hv
    change hessian F p*ᵥv=0
    rw [cubicHessian_mul_swap hom,←cubicHessianMap_apply hom,zero,zero_mulVec]
  have vertex := (vertex_kernel_rank F).2
  have vd : effective F+finrank k (kernelSpace F)=n := by
    rw [kernelSpace,(vertex_kernel_rank F).1,Submodule.span_eq];exact vertex
  have rank := (hessian F p).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at rank
  have pol := smallRadical_polarRank F U sub
  change (hessian F p).rank+finrank k U=n at rank
  have numeric {r u v t d n : ℕ} (a : r+u=n) (b : t+v=n) (c : d+v=u) (large : 8≤r) (nine : t≤9) : d≤1 := by omega
  exact numeric rank vd pol high eff

private theorem polarSpanFinite {k : Type} [Field k] {n : ℕ} (F : Poly k n) (P : Submodule k (Vec k n)) :
    Module.Finite k (Submodule.span k ((fun x ↦ polar F x) '' (P:Set _))) := by
  let D := Fintype.linearCombination k (fun i ↦ pderiv i F)
  have im : P.map D=Submodule.span k ((fun x ↦ polar F x) '' (P:Set _)) := calc
    _ = Submodule.span k (D '' (P:Set _)) := by simpa only [Submodule.span_eq] using (Submodule.map_span D (P:Set _))
    _ = _ := rfl
  rw [←im];infer_instance

private theorem singlePolarSection {k : Type} [Field k] [CharZero k] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (S P : Submodule k (Vec k n)) (sub : P≤S) (sing : (S:Set _)⊆singularCone F)
    (proper : S≠⊤) (one : directionalRank F P≤1)
    (alt : (∀ h∈P,h∈vertex F) ∨ ∃ h∈P,h∉vertex F ∧ ¬Irreducible (polar F h)) :
    ∃ H,invariantSection F H P := by
  rcases alt with vertex|⟨h,hh,nz,red⟩
  · obtain ⟨f,nf,ker⟩ := S.exists_le_ker_of_lt_top proper.lt_top
    exact ⟨f.ker,(Module.Dual.finrank_ker_add_one_of_ne_zero nf).trans (finrank_fin_fun k),sub.trans ker,
      fun x _ y hy ↦ by simpa using eval_add_vertex F (vertex y hy) x 1⟩
  let W := Submodule.span k ((fun v ↦ polar F v) '' (P:Set _))
  let : Module.Finite k W := polarSpanFinite F P
  change polar F h≠0 at nz
  have member (y) (hy : y∈P) : polar F y∈W := Submodule.subset_span ⟨y,hy,rfl⟩
  have rank : finrank k W=1 := by
    have pos : 0<finrank k W := by
      by_contra! empty
      exact nz ((Submodule.mem_bot _).mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero empty) ▸ member h hh))
    change finrank k W≤1 at one
    omega
  let q : W := ⟨polar F h,member h hh⟩
  have nq : q≠0 := fun eq ↦ nz (congrArg Subtype.val eq)
  have scale (y) (hy : y∈P) : ∃ c : k,c • polar F h=polar F y := by
    obtain ⟨c,eq⟩ := (finrank_eq_one_iff_of_ne_zero' q nq).mp rank ⟨polar F y,member y hy⟩
    exact ⟨c,congrArg Subtype.val eq⟩
  obtain ⟨L,R,hl,hr,eq⟩ := SegreFreeCoordinateFrame.split_quadric (cubicPolar_homogeneous hom h) nz red
  obtain ⟨a,rfl⟩ := homogeneous_one hl
  obtain ⟨b,rfl⟩ := homogeneous_one hr
  change polar F h=linForm a*linForm b at eq
  let f (r : Vec k n) := dotProductEquiv k (Fin n) r
  have first : f a≠0 := fun z ↦ nz (by simpa [show a=0 from (dotProductEquiv k _).map_eq_zero_iff.mp z,linForm] using eq)
  have second : f b≠0 := fun z ↦ nz (by simpa [show b=0 from (dotProductEquiv k _).map_eq_zero_iff.mp z,linForm] using eq)
  have vals (s : Vec k n) : eval s (polar F h)=(f a) s*(f b) s := by
    rw [eq,map_mul];simp [linForm,f,dotProductEquiv,dotProduct]
  have cover : (S:Set (Vec k n))⊆((f a).ker:Set (Vec k n))∪((f b).ker:Set (Vec k n)) := by
    intro s hs
    have vanish : eval s (polar F h)=0 := by
      rw [eval_polar_eq_dot_gradient,show gradientAt F s=0 from funext (sing hs).2];simp [dot]
    exact mul_eq_zero.mp ((vals s).symm.trans vanish)
  obtain ⟨g,ng,inside,on⟩ : ∃ g : Module.Dual k (Vec k n),g≠0 ∧ S≤g.ker ∧ ∀ s,g s=0 → eval s (polar F h)=0 := by
    rcases AddSubgroupClass.subset_union.mp cover with left|right
    · exact ⟨f a,first,left,fun s z ↦ (vals s).trans (by rw [z,zero_mul])⟩
    · exact ⟨f b,second,right,fun s z ↦ (vals s).trans (by rw [z,mul_zero])⟩
  have cod := (Module.Dual.finrank_ker_add_one_of_ne_zero ng).trans (finrank_fin_fun k)
  have within := sub.trans inside
  refine ⟨g.ker,cod,within,fun x hx v hv ↦ (sectionVertex_invariant F g.ker cod).2.2 x hx v ⟨within hv,?_⟩⟩
  intro s hs
  obtain ⟨c,scalar⟩ := scale v hv
  rw [←scalar,smul_eq_C_mul,map_mul,on s hs,mul_zero]

private theorem fiveSingleLineFinite_halfSpaceBox (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n)
    (D ε : ℝ) (unit : 1≤D) (ep : 0<ε) :
    ∃ C>(0:ℝ),∀ (F : Poly K n) (S : Submodule K (Vec K n)) (B : ℝ),geoForm 3 F → effective F=9 →
      ¬singularCodim F 1 → 2≤B → coeffHeight F≤B → shortFree F B →
      finrank K S+4=n → (S:Set _)⊆singularCone F → planeHeight S≤D*B^(((n:ℝ)-6)/2) →
      (∃ x : Vec (Alg K) n,eval x (geometric F)=0 ∧ 8≤(hessian (geometric F) x).rank) →
      CardBound (zeroBox F B) (C*B^((n:ℝ)-2+ε)) := by
  obtain ⟨a,ap,cut⟩ := onCubicRankEight_lowHessianBox K n
  obtain ⟨d,dp,count⟩ := fourNormalPolarClasses_half_subset K n hn D ε unit ep
  refine ⟨a+d,add_pos ap dp,?_⟩
  intro F S B geo eff normal two coeff free dim singular price witness
  let X := {p∈zeroBox F B | 8≤(hessian F p).rank}
  have incl : X⊆zeroBox F B := fun _ hp ↦ hp.1
  have regular := count F S B X incl geo normal two coeff free dim singular price (by
    intro p hp P low alt
    have sub : P≤S := Submodule.span_le.mpr (by
      rintro _ ⟨x,⟨_,eq⟩,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero S).mp ((map_sub S.mkQ x p).trans (sub_eq_zero.mpr eq)))
    have zeros := fun x (hx : x∈X) ↦ hx.1.2
    by_cases big : n-6≤finrank K P
    · obtain ⟨rank,H,inv⟩ := fiveSingleLineFinite_largeFibreGeometry geo.1 eff S dim singular X zeros p hp hp.2 big low
      change finrank K P≤n-6 at rank
      exact ⟨by omega,fun _ ↦ ⟨H,inv⟩⟩
    refine ⟨by omega,fun _ ↦ ?_⟩
    by_cases null : P≤(hessian F p).mulVecLin.ker
    · apply singlePolarSection geo.1 S P sub singular (fun eq ↦ by rw [eq,finrank_top,finrank_fin_fun] at dim;omega) _ alt
      let : Module.Finite K (Submodule.span K ((fun v ↦ polar F v) '' ((hessian F p).mulVecLin.ker:Set _))) :=
        polarSpanFinite F _
      exact (Submodule.finrank_mono (Submodule.span_mono (Set.image_mono null))).trans (hessianKernel_directionalRank geo.1 eff.le p hp.2)
    exact fiveSingleLineFinite_activeMarkedSection geo.1 S singular X zeros p hp hp.2 (Or.inr null) low)
  have upper : a*B^((n:ℝ)-2)≤a*B^((n:ℝ)-2+ε) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) ap.le
  have all := ((cut F B geo witness two).weaken upper).union regular
  rw [←add_mul] at all
  apply all.subset
  intro p hp
  by_cases good : 8≤(hessian F p).rank
  · exact Or.inr ⟨hp,good⟩
  exact Or.inl ⟨hp,by omega⟩

/-- All five-output small-fibre cubics with a ground-field singular
codimension-four space of height O(B^((n−6)/2)) have the original
uniform projective count. This permits B² at n=10 and B^(5/2) at n=11. -/
theorem fiveSingleLineFinite_halfSpaceProjective (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n)
    (D : ℝ) (unit : 1≤D) : ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦ fiveSingleLineFiniteLevels F ∧
      coeffHeight F≤B ∧ shortFree F (M*B) ∧ smallSingularFourSpace F (D*B^(((n:ℝ)-6)/2))) := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let I := LinearEquiv.refl K (Vec K n)
  obtain ⟨R,ro,project⟩ := projectiveBoxInCoordinates I
  refine ⟨R,ro,fun ε ep ↦ ?_⟩
  obtain ⟨C,cp,count⟩ := fiveSingleLineFinite_halfSpaceBox K n hn D ε unit ep
  have rp := zero_lt_one.trans_le ro
  refine ⟨C*R^((n:ℝ)-2+ε),mul_pos cp (Real.rpow_pos_of_pos rp _),?_⟩
  rintro F geo B two ⟨model,coeff,free,S,dim,sing,ht⟩
  have bp : 0<B := by linarith
  have grow : B≤R*B := le_mul_of_one_le_left bp.le ro
  have cod := singleLineSmallFibres_singularCodim (f:=5) model
  have normal : ¬singularCodim F 1 := by
    obtain ⟨i,di,hi⟩ := cod
    rintro ⟨j,dj,hj⟩
    have eq : i=j := by exact_mod_cast di.symm.trans dj
    omega
  obtain ⟨N,form,_,finite,_⟩ := model
  have eff : effective F=9 := genericallyFiniteNormal_effective geo.1 N form finite
  have ten : (10:ℝ)≤n := by exact_mod_cast hn
  have raw := count F S (R*B) geo eff normal (two.trans grow) (coeff.trans grow) free dim sing
    (ht.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow bp.le grow (by linarith)) (zero_le_one.trans unit)))
    (N.genericallyFinite_sectionHessian (geo.1.map _) form finite 0)
  have points := project F geo.1 B (by linarith)
  rw [show linearPullback I.toLinearMap F=F from MvPolynomial.funext fun x ↦ eval_linearPullback _ x F] at points
  exact ⟨atHeight_finite _ _,(Nat.cast_le.mpr points).trans (raw.2.trans_eq (by rw [Real.mul_rpow rp.le bp.le,←mul_assoc]))⟩

/-- The full middle estimate is equivalent to its restriction to cubics lacking any
original singular codimension-four space within the half-power height bound. -/
theorem fiveSingleLineRankOneMiddle_iff_halfSpaces (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 10 ≤ n) (D : ℝ) (unit : 1 ≤ D) :
    fiveSingleLineMiddleCount K n (singleLineRankOneModel 5) 4 ↔
    ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ singularCodim F 3 ∧ singleLineRankOneModel 5 F ∧
      B^(((n-9:ℕ):ℝ)/4) < coeffHeight F ∧ coeffHeight F < B^(19/25:ℝ) ∧ shortFree F (M*B) ∧
      ¬smallSingularFourSpace F (D*B^(((n:ℝ)-6)/2))) := by
  constructor
  · rintro ⟨M,mo,count⟩
    exact ⟨M,mo,count.monoFamily fun _ _ _ ⟨c,m,l,h,s,_⟩ ↦ ⟨c,m,l,h,s⟩⟩
  rintro ⟨A,ao,other⟩
  obtain ⟨M,mo,small⟩ := fiveSingleLineFinite_halfSpaceProjective K n hn D unit
  refine ⟨max A M,ao.trans (le_max_left ..),fun ε ep ↦ ?_⟩
  obtain ⟨C,cp,count⟩ := (small.union other) ε ep
  refine ⟨C,cp,?_⟩
  rintro F geo B two ⟨cod,model,lo,hi,free⟩
  have one : 1 ≤ B := by linarith
  have shrink (s : ℝ) (bound : s ≤ max A M) : shortFree F (s*B) := fun v hv ↦ free v
    ⟨hv.1,hv.2.1,fun i w ↦ (hv.2.2 i w).trans (mul_le_mul_of_nonneg_right bound (by linarith))⟩
  apply count F geo B two
  by_cases found : smallSingularFourSpace F (D*B^(((n:ℝ)-6)/2))
  · obtain ⟨N,form,line,finite,fib,_⟩ := model
    have upper := (Real.rpow_le_rpow_of_exponent_le one (by norm_num : (19/25:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    exact Or.inl ⟨⟨N,form,line,finite,fib⟩,hi.le.trans upper,shrink M (le_max_right ..),found⟩
  exact Or.inr ⟨cod,model,lo,hi,shrink A (le_max_left ..),found⟩

end DimensionGrowth
