/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointGaussFibres
public import DimensionGrowth.Statements.Polars
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.ExceptionalCubicComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceSectionCriteria
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.DivisorialCubicSections
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

/-! Singularities of any hyperplane section of a cubic in the
codimension-four branch. The smooth ambient points singular on the
section belong to one Gauss fibre, the one over the hyperplane normal. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] {m n e : ℕ}

/-- An injectively parametrized hyperplane section has singular
dimension at most one more than the ambient singular cone. -/
theorem cubicHyperplane_singularBound [NeZero (3:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (sing : dimAtMost (singularCone F) e) (L : Vec k m →ₗ[k] Vec k n)
    (inj : Function.Injective L) (hyper : m+1=n) :
    dimAtMost (singularCone (linearPullback L F)) (e+1:ℕ) := by
  have rank : finrank k L.range=m := (LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun k)
  have one : finrank k (coordinateAnnihilator L.range)=1 := by
    have eq := coordinateAnnihilator_rank L.range
    rw [rank] at eq
    omega
  obtain ⟨v,_,spans⟩ := finrank_eq_one_iff'.mp one
  let S := singularCone F ∪ cubicGaussDirection F v.val
  have bound := affineDim_le_of_dimAtMost sing
  have size : dimAtMost S (e+1:ℕ) := by
    apply dimAtMost_union
    · exact dimAtMost_of_affineDim_le _ (bound.trans (by exact_mod_cast Nat.le_succ e))
    · apply dimAtMost_of_affineDim_le
      exact (cubicGaussDirection_dimension hom v.val).trans (by simpa using add_le_add_left bound 1)
  have maps (x : Vec k m) (hx : x∈singularCone (linearPullback L F)) : L x∈S := by
    obtain ⟨on,ann⟩ := (singular_linearPullback_iff L F x).mp hx
    by_cases nz : gradientAt F (L x)=0
    · exact Or.inl ⟨on,fun i ↦ congrFun nz i⟩
    have normal : gradientAt F (L x)∈coordinateAnnihilator L.range :=
      (mem_coordinateAnnihilator ..).mpr fun y hy ↦ (dotProduct_comm ..).trans (ann y hy)
    obtain ⟨c,multiple⟩ := spans ⟨_,normal⟩
    have eq : gradientAt F (L x)=c • v.val := (congrArg Subtype.val multiple).symm
    exact Or.inr ⟨on,c,fun zero ↦ nz (by simp [eq,zero]),eq⟩
  obtain ⟨J,left⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  exact dimAtMost_of_affineDim_le _ ((linearImage_dimension_le S _ L J maps (fun z _ ↦ DFunLike.congr_fun left z)).trans
    (affineDim_le_of_dimAtMost size))

/-- In arbitrary dimension a reducible cubic has a singular locus of
affine codimension at most two. Its linear and quadratic factors meet
through the origin; this also covers a repeated factor. -/
theorem cubic_irreducible_of_singularDimension {G : Poly k m} (hom : G.IsHomogeneous 3)
    (sing : dimAtMost (singularCone G) e) (codim : e+2<m) : Irreducible G := by
  classical
  have bound := affineDim_le_of_dimAtMost sing
  have nz : G≠0 := by
    rintro rfl
    have eq : singularCone (0 : Poly k m)=Set.univ := by ext; simp [singularCone]
    rw [eq,affineDim_univ] at bound
    exact (by omega : ¬m≤e) (by exact_mod_cast bound)
  by_contra red
  obtain ⟨A,B,lin,quad,_,factor⟩ := linearQuadricProduct hom nz red
  let M := vanishingIdeal k {(0 : Vec k m)}
  have van {P : Poly k m} {d : ℕ} (p : P.IsHomogeneous (d+1)) : P∈M := by
    apply (mem_vanishingIdeal_singleton_iff ..).mpr
    change eval 0 P=0
    rw [eval_zero]
    exact p.coeff_eq_zero (d:=0) (by simp)
  obtain ⟨P,prime,_,both,lower⟩ := successiveCuts_dimension M [A,B] (by
    intro p hp
    rcases (show p=A ∨ p=B by simpa using hp) with rfl | rfl
    · exact van lin
    · exact van quad) ⊥ (by infer_instance) bot_le
  have inc : zeroLocus k P⊆singularCone G := by
    intro x hx
    have ax : eval x A=0 := hx A (both A (by simp))
    have bx : eval x B=0 := hx B (both B (by simp))
    simp [singularCone,factor,ax,bx]
  have upper := (affineDim_mono inc).trans bound
  rw [affineDim,vanishingIdeal_zeroLocus_eq_radical,prime.radical] at upper
  rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field,zero_add,Nat.card_fin] at lower
  have bad : (m : WithBot ℕ∞)≤(e+2:ℕ) :=
    lower.trans (by simpa using (add_le_add_left upper 2))
  exact (by omega : ¬m≤e+2) (by exact_mod_cast bad)

/-- In singular codimension four and with `n = b + 6`, every geometric hyperplane section is an
integral cubic with projective singular dimension at most `b + 1`. -/
theorem codimFourHyperplane_integral {K : Type} [Field K] [CharZero K]
    {n m b : ℕ} {F : Poly K n} (hom : F.IsHomogeneous 3) (cod : singularCodim F 4)
    (ambient : n=b+6) (L : Vec (Alg K) m →ₗ[Alg K] Vec (Alg K) n) (inj : Function.Injective L)
    (hyper : m+1=n) :
    Irreducible (linearPullback L (geometric F)) ∧ dimAtMost (singularCone (linearPullback L (geometric F))) (b+2:ℕ) := by
  obtain ⟨s,ds,dim⟩ := cod
  have eq : s=b+1 := by omega
  have small := cubicHyperplane_singularBound (hom.map (algebraMap K (Alg K))) (dimAtMost_of_affineDim_le _ ds.le) L inj hyper
  rw [eq] at small
  exact ⟨cubic_irreducible_of_singularDimension (homogeneous_linearPullback L (hom.map _)) small (by omega),small⟩

/-- In every injective frame of its hyperplane span, an actual
top exceptional component equals the whole restricted cubic.
The equality is set-theoretic on the geometric affine cones. -/
theorem exceptionalMidpoint_hyperplaneSection {K : Type} [Field K] [CharZero K]
    {n m b : ℕ} {F : Poly K n} (hom : F.IsHomogeneous 3) (cod : singularCodim F 4) (ambient : n=b+6)
    {C : Set (Vec (Alg K) n)} (comp : topComponent (exceptionalT (geometric F) b) C (n-2))
    (L : Vec (Alg K) m →ₗ[Alg K] Vec (Alg K) n) (inj : Function.Injective L)
    (hyper : m+1=n) (span : L.range=Submodule.span (Alg K) C) :
    let G := linearPullback L (geometric F)
    L '' {z | eval z G=0}=C ∧ Irreducible G ∧ dimAtMost (singularCone G) (b+2:ℕ) := by
  intro G
  obtain ⟨irr,sing⟩ := codimFourHyperplane_integral hom cod ambient L inj hyper
  have subrange : C ⊆ (L.range : Set _) := fun _ hx ↦ span ▸ Submodule.subset_span hx
  have on (x) (hx : x∈C) : eval x (geometric F)=0 :=
    comp.2.2.2 hx (geometric F) (fun y hy ↦ hy.1)
  let T := L ⁻¹' C
  have image : L '' T=C := Set.image_preimage_eq_of_subset subrange
  obtain ⟨J,inv⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have back (x) (hx : x∈C) : L (J x)=x := by
    obtain ⟨z,rfl⟩ := subrange hx
    exact congrArg L (DFunLike.congr_fun inv z)
  have lower : affineDim C≤affineDim T := linearImage_dimension_le T C J L
    (fun x hx ↦ show L (J x)∈C from (back x hx).symm ▸ hx) back
  have nonempty : T.Nonempty := by
    by_contra empty
    have zero : C=∅ := by rw [←image,Set.not_nonempty_iff_eq_empty.mp empty,Set.image_empty]
    exact comp.2.1.ne_top (by rw [zero,vanishingIdeal_empty])
  have zeros (z) (hz : z∈T) : eval z G=0 := (eval_linearPullback L z _).trans (on _ hz)
  have factors (p : Poly (Alg K) n) (van : p∈vanishingIdeal (Alg K) C) : G ∣ linearPullback L p := by
    by_contra coprime
    obtain ⟨d,dd,small⟩ := properIntersection_dimension G _ irr coprime T nonempty zeros
      (fun z hz ↦ (eval_linearPullback L z p).trans (van _ hz))
    rw [comp.2.2.1,dd] at lower
    have dl : n-2≤d := by exact_mod_cast lower
    omega
  have all : T={z | eval z G=0} := by
    ext z
    refine ⟨zeros z,?_⟩
    intro hz
    change L z∈C
    rw [←comp.1]
    intro p hp
    change eval (L z) p=0
    obtain ⟨q,eq⟩ := factors p hp
    rw [←eval_linearPullback L z p,eq,map_mul,show eval z G=0 from hz,zero_mul]
  exact ⟨all ▸ image,irr,sing⟩

/-- A nonspanning top cubic has a frame of its original hyperplane.
Any bound for its integral section in that frame transfers to the restricted cubic. -/
theorem exceptionalMidpoint_hyperplaneEffectiveFrame {K : Type} [Field K] [CharZero K]
    {n b : ℕ} {F : Poly K n} (hn : 10≤n) (ambient : n=b+6) (geo : geoForm 3 F) (cod : singularCodim F 4)
    {C : Set (Vec (Alg K) n)} (comp : topComponent (exceptionalT (geometric F) b) C (n-2))
    (degree : coneDegree C (n-3) 3) (proper : Submodule.span (Alg K) C≠⊤)
    (bound : ∀ L : Vec (Alg K) (n-1) →ₗ[Alg K] Vec (Alg K) n, Function.Injective L →
      L.range=Submodule.span (Alg K) C → let G := linearPullback L (geometric F)
      L '' {z | eval z G=0}=C → Irreducible G → dimAtMost (singularCone G) (b+2:ℕ) → effective G≤6) :
    ∃ u : Fin (n-1) → Vec (Alg K) n, LinearIndependent (Alg K) u ∧
      Submodule.span (Alg K) (Set.range u)=Submodule.span (Alg K) C ∧ effective (restricted (geometric F) u)≤6 := by
  obtain ⟨u,ind,span⟩ := nonspanningCubic_hyperplaneFrame (by omega) comp.2.2.1 degree proper
  let A := (Matrix.of u)ᵀ
  let L := A.mulVecLin
  have injective : Function.Injective L := Matrix.mulVec_injective_iff.mpr ind
  have rangeL : L.range=Submodule.span (Alg K) C := A.range_mulVecLin.trans span
  obtain ⟨image,irr,sing⟩ := exceptionalMidpoint_hyperplaneSection geo.1 cod ambient comp L injective (by omega) rangeL
  have eq : restricted (geometric F) u=linearPullback L (geometric F) := by
    have col : L.toMatrix'.col=u := by rw [show L=A.mulVecLin from rfl,Matrix.toMatrix'_mulVecLin]; rfl
    rw [←col]; rfl
  exact ⟨u,ind,span,eq ▸ bound L injective rangeL image irr sing⟩

/-- In the remaining branch of `Claim.topShiftComponents`, the hyperplane section is
already known to be integral, to equal the indicated component in its
original embedding, and to have the asserted singular dimension bound. -/
theorem topShiftComponents_of_integralSections (cuts : Claim.codimFourShifts) (minimal : Claim.minimalDegree)
    (remaining : ∀ (K : Type) [Field K] [CharZero K] (n b : ℕ) (F : Poly K n), 10≤n → n=b+6 →
      geoForm 3 F → singularCodim F 4 → n-effective F<b →
      ∀ C, topComponent (exceptionalT (geometric F) b) C (n-2) → coneDegree C (n-3) 3 →
      ∀ L : Vec (Alg K) (n-1) →ₗ[Alg K] Vec (Alg K) n, Function.Injective L →
        L.range=Submodule.span (Alg K) C → let G := linearPullback L (geometric F)
        L '' {z | eval z G=0}=C → Irreducible G → dimAtMost (singularCone G) (b+2:ℕ) → effective G≤6) :
    Claim.topShiftComponents := by
  apply topShiftComponents_of_hyperplaneSections cuts minimal
  intro K _ _ n b F hn ambient geo cod vertexDim G C comp degree rank
  have proper : Submodule.span (Alg K) C≠⊤ := by
    intro full
    rw [full,finrank_top,finrank_fin_fun] at rank
    omega
  exact exceptionalMidpoint_hyperplaneEffectiveFrame hn ambient geo cod comp degree proper
    (remaining K n b F hn ambient geo cod vertexDim C comp degree)

end DimensionGrowth
