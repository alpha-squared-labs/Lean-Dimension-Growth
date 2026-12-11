/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarSliceFrequencies
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicHyperplaneGauss
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarJacobianGraphs

/-! Every frequency hyperplane cuts the expected dimension on the
quadratic-cubic complete intersections of `Claim.polarSlice`. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] {m : ℕ} {Q F : Poly k m}

omit [IsAlgClosed k] in
private theorem positiveHomogeneous_origin {d : ℕ} {P : Poly k m}
    (hom : P.IsHomogeneous (d+1)) : eval 0 P=0 := by
  rw [eval_zero]
  exact hom.coeff_eq_zero (d:=0) (by simp)

/-- A quadric containing the frequency hyperplane would be a product
with its linear equation. Along both factors and the cubic the full
pair has a singular locus of dimension at least m-3. -/
theorem polarPair_quadricNonzeroOnHyperplane (width : 5≤m) (quad : Q.IsHomogeneous 2)
    (cubic : F.IsHomogeneous 3) (small : dimAtMost (singularCI ![Q,F]) 1)
    (v : Vec k m) (nv : v≠0) : ∃ x : Vec k m, v ⬝ᵥ x=0 ∧ eval x Q≠0 := by
  by_contra! van
  obtain ⟨P,factor⟩ := linForm_dvd_of_vanish v nv Q van
  obtain ⟨j,nj⟩ := Function.ne_iff.mp nv
  change v j≠0 at nj
  let L := linForm v
  let D := pderiv j Q
  have linear : L.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_C_mul_X (v i) i
  have cut : D.IsHomogeneous 1 := quad.pderiv
  have lower := equations_lower [L,D,F] (by
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨positiveHomogeneous_origin linear,positiveHomogeneous_origin cut,positiveHomogeneous_origin cubic⟩)
  let S := {x : Vec k m | ∀ p∈[L,D,F],eval x p=0}
  have sub : S ⊆ singularCI ![Q,F] := by
    intro x hx
    have lx : eval x L=0 := hx L (by simp)
    have fx : eval x F=0 := hx F (by simp)
    have deriv (i : Fin m) : eval x (pderiv i Q)=v i*eval x P := by
      rw [factor,Derivation.leibniz,pderiv_linForm]
      simp only [smul_eq_mul,map_add,map_mul,eval_C,show eval x (linForm v)=0 from lx,zero_mul,zero_add,mul_comm (eval x P)]
    have px : eval x P=0 := (mul_eq_zero.mp ((deriv j).symm.trans (hx D (by simp)))).resolve_left nj
    have qx : eval x Q=0 := by rw [factor,map_mul,px,mul_zero]
    have grad : gradientAt Q x=0 := funext fun i ↦ (deriv i).trans (by rw [px,mul_zero]; rfl)
    refine ⟨fun i ↦ ?_,(pairRank ..).mpr (Or.inr ⟨0,by rw [zero_smul,grad]⟩)⟩
    fin_cases i
    · exact qx
    · exact fx
  have upper := (affineDim_mono sub).trans (affineDim_le_of_dimAtMost small)
  change (m : WithBot ℕ∞)≤affineDim S+3 at lower
  have impossible : m≤1+3 := by exact_mod_cast lower.trans (add_le_add_left upper 3)
  omega

/-- A smooth cubic and a pair with singular cone of dimension at most
one cut every nonzero frequency in the expected affine dimension.
This holds in all widths at least five and in characteristic other
than three. -/
theorem polarPair_frequencySectionDimension [NeZero (3:k)] (width : 5≤m)
    (quad : Q.IsHomogeneous 2) (cubic : F.IsHomogeneous 3) (smooth : singularCone F⊆{0})
    (small : dimAtMost (singularCI ![Q,F]) 1) (v : Vec k m) (nv : v≠0) :
    affineDim (homogeneousSection Q F (linForm v))=↑(m-3) := by
  let l := dotProductEquiv k (Fin m) v
  let H := l.ker
  let d := finrank k H
  have hd : d+1=m := by
    simpa only [finrank_fin_fun] using l.finrank_ker_add_one_of_ne_zero ((dotProductEquiv k _).map_ne_zero_iff.mpr nv)
  let E := (finBasis k H).equivFun.symm
  let A := H.subtype.comp E.toLinearMap
  have inj : Function.Injective A := H.subtype_injective.comp E.injective
  obtain ⟨J,inv⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have back (x : Vec k m) (hx : x∈H) : A (J x)=x := by
    obtain ⟨u,eq⟩ := E.surjective ⟨x,hx⟩
    have val : A u=x := congrArg Subtype.val eq
    rw [←val,show J (A u)=u from DFunLike.congr_fun inv u]
  obtain ⟨x,hx,nonzero⟩ := polarPair_quadricNonzeroOnHyperplane width quad cubic small v nv
  have qn : linearPullback A Q≠0 := by
    intro zero
    apply nonzero
    rw [←back x hx,←eval_linearPullback,zero,map_zero]
  have sing : dimAtMost (singularCone F) (0:ℕ) := dimAtMost_zero_of_finite ((Set.finite_singleton _).subset smooth)
  have cut := cubicHyperplane_singularBound cubic sing A inj hd
  have qhom := homogeneous_linearPullback A quad
  have fhom := homogeneous_linearPullback A cubic
  have pair := (polarPair_ambientDimension fhom qhom qn (by change 1+2<d;omega) cut).2
  let T := {u | eval u (linearPullback A Q)=0 ∧ eval u (linearPullback A F)=0}
  have localDim : affineDim T=↑(d-2) := (pairSection_expectedDimension (by change 2≤d;omega)
    (positiveHomogeneous_origin qhom) (positiveHomogeneous_origin fhom) pair).2.2
  let S := homogeneousSection Q F (linForm v)
  have value (y : Vec k m) : eval y (linForm v)=v ⬝ᵥ y := by simp [linForm,dotProduct]
  have on {y : Vec k m} (hy : y∈S) : y∈H := (value y).symm.trans hy.2.2
  have fromT (u : Vec k d) (hu : u∈T) : A u∈S := ⟨(eval_linearPullback A u Q).symm.trans hu.1,
    (eval_linearPullback A u F).symm.trans hu.2,(value _).trans (E u).property⟩
  have fromS (y : Vec k m) (hy : y∈S) : J y∈T := by
    change eval (J y) (linearPullback A Q)=0 ∧ eval (J y) (linearPullback A F)=0
    rw [eval_linearPullback,eval_linearPullback,back y (on hy)]
    exact ⟨hy.1,hy.2.1⟩
  have same := (linearImage_dimension_le T S J A fromS (fun y hy ↦ back y (on hy))).antisymm
    (linearImage_dimension_le S T A J fromT (fun u _ ↦ DFunLike.congr_fun inv u))
  exact same.trans (localDim.trans (by exact_mod_cast (show d-2=m-3 by omega)))

/-- In the finite-field frequency estimate the smooth cubic top and
the original singular-cone bound give both of Katz's geometric
dimension premises, for the actual frequency after base change. -/
theorem polarSlice_nonzeroFrequency_of_smoothTop {H : EtaleData} (katz : Claim.singularAtInfinity H)
    (m : ℕ) (hm : m=5 ∨ m=6) :
    ∃ (C : ℝ) (p₀ : ℕ), ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (q f : Poly k m) (ψ : AddChar k ℂ) (v : Vec k m) (j : ℕ),
        q.totalDegree=2 → f.totalDegree=3 → smoothTop f → ψ≠1 → v≠0 →
        let Q := atInfinity q
        let F := atInfinity f
        let L := geometric (linForm v)
        dimAtMost (singularCI ![Q,F]) 1 → dimAtMost (singularCI ![Q,F,L]) j →
        ‖phaseSum ψ {x | eval x q=0 ∧ eval x f=0} (dot v)‖ ≤
          C*residueSize k^(((m:ℝ)-2+j)/2) := by
  obtain ⟨C,p,bound⟩ := polarSlice_nonzeroFrequency katz m hm
  refine ⟨C,max p 3,?_⟩
  intro k _ _ char q f ψ v j dq df smooth nontriv nv Q F L small frequency
  have high : 3<ringChar (Alg k) := ((le_max_right p 3).trans_lt char).trans_eq (Algebra.ringChar_eq k (Alg k))
  let : NeZero (3:Alg k) := ⟨fun zero ↦ high.not_ge (Nat.le_of_dvd (by decide : 0<3)
    ((ringChar.spec (Alg k) 3).mp (by simpa using zero)))⟩
  let v' := extendVec (algebraMap k (Alg k)) v
  have nv' : v'≠0 := by
    intro zero
    apply nv
    funext i
    exact (map_eq_zero_iff _ (algebraMap k (Alg k)).injective).mp (congrFun zero i)
  have form : L=linForm v' := by simp [L,v',geometric,linForm,extendVec]
  have qh : Q.IsHomogeneous 2 := by
    change (atInfinity q).IsHomogeneous 2
    rw [atInfinity,dq]; exact (homogeneousComponent_isHomogeneous _ _).map _
  have fh : F.IsHomogeneous 3 := by
    change (atInfinity f).IsHomogeneous 3
    rw [atInfinity,df]; exact (homogeneousComponent_isHomogeneous _ _).map _
  obtain ⟨x,_,active⟩ := polarPair_quadricNonzeroOnHyperplane (by omega) qh fh small v' nv'
  have nonzero : Q≠0 := fun eq ↦ active (eq ▸ map_zero _)
  have sd : dimAtMost (singularCone F) (0:ℕ) :=
    dimAtMost_zero_of_finite ((Set.finite_singleton _).subset smooth)
  have extent := (polarPair_ambientDimension fh qh nonzero (by omega) sd).2
  have full := (pairSection_expectedDimension (by omega) (positiveHomogeneous_origin qh)
    (positiveHomogeneous_origin fh) extent).2.2
  have sectionDim : affineDim (homogeneousSection Q F L)=↑(m-3) := by
    rw [form]
    exact polarPair_frequencySectionDimension (by omega) qh fh smooth small v' nv'
  exact bound k ((le_max_left ..).trans_lt char) q f ψ v j dq df nontriv nv full sectionDim frequency

end DimensionGrowth
