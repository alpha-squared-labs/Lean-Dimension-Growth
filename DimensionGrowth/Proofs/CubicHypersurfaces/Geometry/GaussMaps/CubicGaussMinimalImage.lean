/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.MaximalCubicGaussFibres
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.ScalarInvariantTopComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicGradientLevels
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.SectionComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectiveChartDegree
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import all DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeComponents
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! A Gauss cone attaining the smallest possible dimension forces large
vertex space. Off the proper cut for maximal projective fibres, fixing
a nonzero gradient coordinate removes the scalar direction. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] {n e a : ℕ}

/-- Cutting a scalar-stable set by an equation which misses the origin
lowers its dimension by at least one, even if the original set is open.
Every component of maximum possible dimension would itself be a cone. -/
theorem scalarStable_nonzeroLevel_dimension {S : Set (Vec k n)} (size : dimAtMost S (e+1:ℕ))
    (scale : ∀ t : k, t≠0 → ∀ x∈S, t • x∈S) (q : Poly k n) (c : k) (off : eval 0 q≠c) :
    dimAtMost {x∈S | eval x q=c} e := by
  classical
  let T := {x∈S | eval x q=c}
  have sub : T⊆S := fun _ hx ↦ hx.1
  rcases dimAtMost_subset sub size with empty | ⟨r,dim,small⟩
  · exact Or.inl empty
  by_cases low : r≤e
  · exact Or.inr ⟨r,dim,by exact_mod_cast low⟩
  have eq : r=e+1 := by omega
  let I := vanishingIdeal k T
  have proper : I≠⊤ := by
    intro top
    have bot : affineDim T=⊥ := by rw [affineDim,show vanishingIdeal k T=⊤ from top,ringKrullDim_eq_bot_of_subsingleton]
    rw [bot] at dim
    exact WithBot.bot_ne_coe dim
  obtain ⟨P,minimal,maximal⟩ := maximal_quotient_component I proper
  have : P.IsPrime := minimal.isPrime
  let C := zeroLocus k P
  have idealC : vanishingIdeal k C=P := IsPrime.vanishingIdeal_zeroLocus P
  have closed : algebraicSet C := by rw [algebraicSet,idealC]
  have component : topComponent S C (e+1) :=
    ⟨closed,idealC ▸ minimal.isPrime,by rw [affineDim,idealC,maximal,←eq]; exact dim,
      zeroLocus_anti_mono ((vanishingIdeal_anti_mono sub).trans minimal.le)⟩
  have cone := scalarStable_topComponent_closedCone size scale component
  have ne : C.Nonempty := Set.ne_empty_iff_nonempty.mp fun empty ↦ minimal.isPrime.ne_top
    (by rw [←idealC,empty,vanishingIdeal_empty])
  obtain ⟨x,hx⟩ := ne
  have origin : (0 : Vec k n)∈C := by simpa using cone.2 (0:k) x hx
  have vanish : q-MvPolynomial.C c∈I := fun z hz ↦ by
    change eval z (q-MvPolynomial.C c)=0
    rw [map_sub,eval_C,hz.2,sub_self]
  have zero : eval (0 : Vec k n) (q-MvPolynomial.C c)=0 := origin _ (minimal.le vanish)
  exact (off (sub_eq_zero.mp (by simpa using zero))).elim

/-- A nonzero affine gradient level loses one more dimension than its
projective-direction cone. The removed equation is a homogeneous
quadratic partial evaluated at a fixed nonzero value. -/
theorem cubicGaussDirection_nonzeroLevel {F : Poly k n} (hom : F.IsHomogeneous 3)
    {v : Vec k n} (nz : v≠0) (size : dimAtMost (cubicGaussDirection F v) (e+1:ℕ)) :
    dimAtMost {x | eval x F=0 ∧ gradientAt F x=v} e := by
  obtain ⟨j,pivot⟩ := Function.ne_iff.mp nz
  change v j≠0 at pivot
  have quad : (pderiv j F).IsHomogeneous 2 := hom.pderiv
  have atZero : eval (0 : Vec k n) (pderiv j F)=0 := by simpa using quad.eval_smul (0:k) (0 : Vec k n)
  have scale (t : k) (nt : t≠0) (x : Vec k n) (hx : x∈cubicGaussDirection F v) : t • x∈cubicGaussDirection F v := by
    obtain ⟨on,s,ns,grad⟩ := hx
    refine ⟨by rw [hom.eval_smul,on,mul_zero],t^2*s,mul_ne_zero (pow_ne_zero _ nt) ns,?_⟩
    rw [cubicGradient_smul hom,grad,smul_smul]
  apply dimAtMost_subset (T:={x∈cubicGaussDirection F v | eval x (pderiv j F)=v j}) _
    (scalarStable_nonzeroLevel_dimension size scale _ _ (atZero ▸ Ne.symm pivot))
  rintro x ⟨on,grad⟩
  exact ⟨⟨on,1,one_ne_zero,grad.trans (one_smul k v).symm⟩,congrFun grad j⟩

private theorem cubicGaussOpen_dimension [CharZero k] {F H : Poly k n}
    (hom : F.IsHomogeneous 3) (irr : Irreducible F) (proper : ¬ F ∣ H)
    (image : dimAtMost (gaussCone F) a)
    (levels : ∀ v : Vec k n, v≠0 → (∃ x, eval x F=0 ∧ eval x H≠0 ∧ gradientAt F x=v) →
      dimAtMost {x | eval x F=0 ∧ gradientAt F x=v} e) : n≤a+e+1 := by
  obtain ⟨j,nj⟩ : ∃ i, pderiv i F≠0 := by
    by_contra! z
    have eq := hom.sum_X_mul_pderiv
    simp only [z,mul_zero,Finset.sum_const_zero,nsmul_eq_mul] at eq
    exact irr.ne_zero ((mul_eq_zero.mp eq.symm).resolve_left (by norm_num))
  have properDeriv : ¬ F ∣ pderiv j F := by
    intro dvd
    have le := totalDegree_le_of_dvd_of_isDomain dvd nj
    rw [hom.totalDegree irr.ne_zero,hom.pderiv.totalDegree nj] at le
    omega
  let J := Ideal.span {F}
  have prime : J.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  let D := H*pderiv j F
  have nd : D∉J := fun mem ↦ (irr.prime.dvd_or_dvd (Ideal.mem_span_singleton.mp mem)).elim proper properDeriv
  let U : Chart k n := ⟨[F],[D]⟩
  have on (x : Vec k n) : x∈U.carrier ↔ eval x F=0 ∧ eval x D≠0 := by simp [U,Chart.carrier]
  have dense : vanishingIdeal k U.carrier=J := le_antisymm
    (vanishingIdeal_le_prime_of_open J prime D nd _ (fun x hx nonzero ↦
      (on x).mpr ⟨hx F (Ideal.mem_span_singleton_self _),nonzero⟩))
    ((Ideal.span_singleton_le_iff_mem _).mpr (fun x hx ↦ ((on x).mp hx).1))
  have dim : affineDim U.carrier+1=(n : WithBot ℕ∞) := by
    rw [affineDim,dense]
    simpa only [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field,zero_add,Nat.card_fin]
      using affineHypersurface_dimension F irr.ne_zero irr.not_isUnit
  have regular (x) (hx : x∈U.carrier) : eval x H≠0 ∧ gradientAt F x≠0 := by
    have d : eval x H*eval x (pderiv j F)≠0 := by simpa [D] using ((on x).mp hx).2
    exact ⟨left_ne_zero_of_mul d,fun zero ↦ right_ne_zero_of_mul d (congrFun zero j)⟩
  have base : (fun x i ↦ eval x (pderiv i F)) '' U.carrier⊆gaussCone F := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,((on x).mp hx).1,fun sing ↦ (regular x hx).2 (funext sing.2),1,fun i ↦ (one_mul _).symm⟩
  have fibre (v : Vec k n) : dimAtMost {x | x∈U.carrier ∧ ∀ i, eval x (pderiv i F)=v i} e := by
    let V := {x | x∈U.carrier ∧ ∀ i, eval x (pderiv i F)=v i}
    rcases V.eq_empty_or_nonempty with empty | ⟨x,hx⟩
    · exact Or.inl empty
    have grad : gradientAt F x=v := funext hx.2
    apply dimAtMost_subset (T:={z | eval z F=0 ∧ gradientAt F z=v}) _
      (levels v (grad ▸ (regular x hx.1).2) ⟨x,((on x).mp hx.1).1,(regular x hx.1).1,grad⟩)
    exact fun z hz ↦ ⟨((on z).mp hz.1).1,funext hz.2⟩
  obtain ⟨s,bounded⟩ := U.exists_bound
  have count := constructible_fibre_dimension U.carrier ⟨_,Chart.complexity_carrier bounded⟩ (fun i ↦ pderiv i F) fibre
  have upper := count.trans (add_le_add_left ((affineDim_mono base).trans (affineDim_le_of_dimAtMost image)) (e : WithBot ℕ∞))
  have h := add_le_add_left upper 1
  rw [dim] at h
  exact_mod_cast h

/-- The affine Gauss cone and the affine singular cone have dimensions
with sum at least n−1. This gives the lower bound on the singular
dimension of the integral hyperplane section in the polar pencil estimates in singular codimension four. -/
theorem cubicGaussImage_singularLower [CharZero k] {F : Poly k n}
    (hom : F.IsHomogeneous 3) (irr : Irreducible F)
    (sing : dimAtMost (singularCone F) e) (image : dimAtMost (gaussCone F) a) : n≤a+e+1 := by
  apply cubicGaussOpen_dimension (H:=1) hom irr (fun dvd ↦ irr.not_isUnit (isUnit_of_dvd_one dvd)) image
  intro v _ _
  apply dimAtMost_of_affineDim_le
  exact (affineDim_mono (S:={x | eval x F=0 ∧ gradientAt F x=v}) (T:={x | gradientAt F x=v}) (fun x hx ↦ hx.2)).trans
    ((cubicGradient_level_dimension hom v).trans (affineDim_le_of_dimAtMost sing))

/-- When the preceding lower bound on the Gauss dimension is sharp,
the vector vertex is at least as large as the singular cone dimension. -/
theorem cubicGaussImage_extremalVertex [CharZero k] {F : Poly k n}
    (hom : F.IsHomogeneous 3) (irr : Irreducible F)
    (sing : dimAtMost (singularCone F) (e+1:ℕ)) (image : dimAtMost (gaussCone F) a)
    (tight : a+e+1<n) : e+1≤n-effective F := by
  by_contra! small
  obtain ⟨H,proper,cut⟩ := maximalGaussFibre_properPolarCut hom irr sing small
  apply tight.not_ge (cubicGaussOpen_dimension (H:=H) hom irr proper image ?_)
  rintro v nz ⟨x,_,oh,grad⟩
  apply cubicGaussDirection_nonzeroLevel hom nz
  by_contra large
  exact oh (cut x (grad ▸ nz) (grad ▸ large))

/-- For the hyperplane section of the polar pencil estimates in singular codimension four, a Gauss
surface leaves two possibilities: at most four effective variables, or the maximal remaining
singular dimension b+2 on the affine cone. -/
theorem cubicGaussSurface_sectionCases [CharZero k] {F : Poly k n} {b : ℕ}
    (ambient : n=b+5) (hom : F.IsHomogeneous 3) (irr : Irreducible F)
    (sing : dimAtMost (singularCone F) (b+2:ℕ)) (image : dimAtMost (gaussCone F) 3) :
    effective F≤4 ∨ affineDim (singularCone F)=(b+2:ℕ) := by
  by_cases small : dimAtMost (singularCone F) (b+1:ℕ)
  · have vertex := cubicGaussImage_extremalVertex (a:=3) (e:=b) hom irr small image (by omega)
    exact Or.inl (by omega)
  rcases sing with empty | ⟨s,dim,le⟩
  · exact (small (Or.inl empty)).elim
  have exactSize : s=b+2 := by
    by_contra ne
    exact small (Or.inr ⟨s,dim,by omega⟩)
  exact Or.inr (exactSize ▸ dim)

end DimensionGrowth
