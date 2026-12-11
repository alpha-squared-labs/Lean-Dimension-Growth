/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSmallImageEndpointTests
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.QuaternaryFiniteGeometricPair
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryOutputLine
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.NonzeroCentreLevels
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreOutputDescent
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseEndpointStrata
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointParameterCounts
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.PolynomialMapImageDimension

/-! Finite projective lines on a small image force the three-dimensional
endpoint strata into at most five original displacement-frequency parameters. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] [IsAlgClosed k] {f : ℕ} {M : NormalForms k 4 f}

/-- The entire affine pencil, including excluded scalar ratios, lies in the
actual image closure whenever a nonopposite fibre has dimension at least three. -/
theorem finiteBase_endpointPencil_in_closure
    (levels : ∀ y≠0,affineDim (M.fiber y)≤1) (p : Vec k 4) (v : Vec k f)
    (large : 3≤affineDim (twoEndpointFiber M p v)) (s a : k) :
    s • v+a • M.mapValue p∈zeroLocus k (vanishingIdeal k (Set.range M.mapValue)) := by
  rcases (zeroCentreEndpointFiber M p v).eq_empty_or_nonempty with empty|⟨z,hz⟩
  · rw [twoEndpointFiber_splitCentre,empty,Set.union_empty] at large
    obtain ⟨b,r,sum,prod⟩ := prescribedCentreScalars s a
    have centre : centreOutput v (M.mapValue p) ![b,r]=s • v+a • M.mapValue p := by
      simp only [centreOutput,Matrix.cons_val_zero,Matrix.cons_val_one,neg_add_rev,←neg_smul,sum,prod,add_comm]
    rw [←centre];intro g hg
    have van (y) (hy : y∈exceptionalOutputCone M) : eval y g=0 := by
      apply hy g
      rintro w (rfl|⟨⟨u,root⟩,_⟩)
      · have at0 : M.mapValue 0=0 := by
          funext i;change eval 0 (M.outputs i)=0;rw [eval_zero];exact (M.quadratic i).coeff_eq_zero (by simp)
        exact hg 0 ⟨0,at0⟩
      · exact hg w ⟨u,root⟩
    let G := aeval (centreOutputPolys v (M.mapValue p)) g
    have zero : G=0 := by
      by_contra nz
      exact (by decide : ¬(3:WithBot ℕ∞)≤2) (large.trans (affineDim_le_of_dimAtMost (d:=2)
        (centre_small_of_separator M levels p v g van nz)))
    have ev : eval ![b,r] G=eval (centreOutput v (M.mapValue p) ![b,r]) g := by
      change aeval (R:=k) ![b,r] (aeval _ g)=_
      rw [comp_aeval_apply,aeval_eq_eval]
      exact congrArg (fun x : Vec k f ↦ eval x g) (funext fun i ↦ centreOutput_eval _ _ i _)
    change eval _ g=0
    rw [←ev,zero,map_zero]
  · let c := -(back z 0*back z 1/(back z 0+back z 1))
    have prop : v=c • M.mapValue p := zeroCentre_proportional M p v hz
    obtain ⟨r,eq⟩ := IsAlgClosed.exists_pow_nat_eq (s*c+a) (by decide : 0<2)
    apply zeroLocus_vanishingIdeal_le
    exact ⟨r • p,by rw [prop,smul_smul,←add_smul,←eq];exact funext fun i ↦ (M.quadratic i).eval_smul r p⟩

private theorem planePairs_dimension (M : NormalForms k 4 f) (four : 4≤f) (W : Submodule k (Vec k f))
    (two : finrank k W=2) :
    dimAtMost {z : Vec k (4+f) | M.mapValue (front (n:=f) z)∈W ∧ back (m:=4) z∈W} 5 := by
  have proper : W≠⊤ := fun eq ↦ by rw [eq,finrank_top,finrank_fin_fun] at two;omega
  obtain ⟨l,nf,ann⟩ := W.exists_le_ker_of_lt_top proper.lt_top
  let Q := aeval (R:=k) M.outputs (functionalPolynomial l)
  have ev (x) : eval x Q=l (M.mapValue x) := by
    change aeval (R:=k) x (aeval _ _)=_
    rw [comp_aeval_apply,aeval_eq_eval,eval_functionalPolynomial];rfl
  have nz : Q≠0 := by
    intro zero
    have cover : Submodule.span k (Set.range M.mapValue)≤l.ker := Submodule.span_le.mpr (by
      rintro _ ⟨x,rfl⟩;exact (ev x).symm.trans (zero ▸ map_zero _))
    rw [normalQuadrics_spanValues] at cover
    exact nf (LinearMap.ker_eq_top.mp (top_unique cover))
  obtain ⟨forms,_,locus⟩ := subspace_linearEquations W
  let A : Chart k 4 := ⟨[Q],[]⟩
  let V : Chart k f := ⟨forms,[]⟩
  have readW : V.carrier=(W : Set (Vec k f)) := by
    rw [←locus,zeroLocus_span]
    ext x;simp [V,Chart.carrier]
  have cap : dimAtMost A.carrier 3 := dimAtMost_subset (fun x hx ↦ hx.1 Q (by simp [A])) (hypersurface_dimAtMost nz)
  have plane : dimAtMost V.carrier 2 := by
    rw [readW];exact dimAtMost_of_affineDim_le _ (by rw [subspace_affineDim,two])
  apply dimAtMost_subset _ (A.product_dimension V cap plane)
  rintro z ⟨on,mem⟩
  apply (A.product_mem V z).mpr
  refine ⟨?_,readW.symm ▸ mem⟩
  have hz : eval (front (n:=f) z) Q=0 := (ev _).trans (ann on)
  have readA (t : Vec k 4) : t∈A.carrier ↔ eval t Q=0 := by simp [A,Chart.carrier]
  exact (readA (front (n:=f) z)).mpr hz

private theorem finitePlanePairs_dimension (M : NormalForms k 4 f) (four : 4≤f) (E : Finset (Submodule k (Vec k f))) :
    dimAtMost {z : Vec k (4+f) | ∃ W∈E,finrank k W=2 ∧ M.mapValue (front (n:=f) z)∈W ∧ back (m:=4) z∈W} 5 := by
  classical
  induction E using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | insert W E new ih =>
    by_cases dim : finrank k W=2
    · apply dimAtMost_subset _ (dimAtMost_union (planePairs_dimension M four W dim) ih)
      rintro z ⟨V,mem,h⟩
      rcases Finset.mem_insert.mp mem with rfl|old
      · exact Or.inl h.2
      · exact Or.inr ⟨V,old,h⟩
    apply dimAtMost_subset _ ih
    rintro z ⟨V,mem,h⟩
    rcases Finset.mem_insert.mp mem with rfl|old
    · exact (dim h.1).elim
    · exact ⟨V,old,h⟩

private theorem proportionalPairs_dimension {k : Type} [Field k] [IsAlgClosed k] {f : ℕ}
    (M : NormalForms k 4 f) : dimAtMost {z : Vec k (4+f) |
      ∃ c : k, back z = c • M.mapValue (front z)} 5 := by
  let P : Fin 4 → Poly k (4+1) := fun i ↦ X (i.castAdd 1)
  let Q (j : Fin f) : Poly k (4+1) := X ((0 : Fin 1).natAdd 4) * rename (Fin.castAdd 1) (M.outputs j)
  let G := Fin.append P Q
  apply dimAtMost_subset (T := parametrizedImage (Set.univ : Set (Vec k 4)) G)
  · rintro z ⟨c, eq⟩
    refine ⟨front z, Set.mem_univ _, ![c], funext fun i ↦ ?_⟩
    cases i using Fin.addCases with
    | left i => simp [G, P, front]
    | right j =>
      change eval _ (G (j.natAdd 4)) = back z j
      rw [show G (j.natAdd 4) = Q j from Fin.append_right P Q j, eq]
      change eval _ (X ((0 : Fin 1).natAdd 4) * rename (Fin.castAdd 1) (M.outputs j)) =
        c * eval (front z) (M.outputs j)
      rw [map_mul, eval_X, Fin.append_right, eval_rename]
      exact congrArg (fun w ↦ c * eval w (M.outputs j)) (funext (Fin.append_left (front z) ![c]))
  · apply dimAtMost_of_affineDim_le
    exact (parametrizedImage_dimension (Set.univ : Set (Vec k 4)) G).trans (by rw [affineDim_univ]; norm_num)


/-- The finite family is allowed to depend on the geometric image.
Specialization later preserves the dimension bound itself. -/
theorem finiteBase_thinEndpoints_of_imageLines (M : NormalForms k 4 f) (four : 4≤f) (finite : M.base.Finite)
    (size : affineDim (Set.range M.mapValue)≤4)
    (lines : ∃ L : Finset (Submodule k (Vec k f)),∀ (y v : Vec k f),y≠0 →
      (∀ s t : k,s • v+t • y∈zeroLocus k (vanishingIdeal k (Set.range M.mapValue))) →
      (∃ a : k,v=a • y) ∨ ∃ W∈L,finrank k W=2 ∧ y∈W ∧ v∈W) : M.thinThreeEndpoints := by
  obtain ⟨L,line⟩ := lines
  let I := vanishingIdeal k (Set.range M.mapValue)
  obtain ⟨eqs,gen⟩ := I.fg_of_isNoetherianRing
  let V : Chart k f := ⟨eqs.toList,[]⟩
  let U : Chart k 4 := ⟨List.ofFn M.outputs,[]⟩
  have image : V.carrier=zeroLocus k I := by
    rw [←gen,zeroLocus_span];ext x;simp [V,Chart.carrier]
  have base : U.carrier=M.fiber 0 := by ext p;simp [U,Chart.carrier,NormalForms.fiber,NormalForms.mapValue,funext_iff]
  have dimV : dimAtMost V.carrier 4 := by
    rw [image]
    apply dimAtMost_of_affineDim_le
    rwa [affineDim,(vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le _)).antisymm (le_vanishingIdeal_zeroLocus _)]
  have dimU := base.symm ▸ normalForms_finiteBase_fibers M finite 0
  have union := dimAtMost_union ((U.product_dimension V (d:=1) (e:=4) dimU dimV))
    (dimAtMost_union (proportionalPairs_dimension M) (finitePlanePairs_dimension M four L))
  apply dimAtMost_subset _ union
  intro z high
  let p := front (n:=f) z
  let v := back (m:=4) z
  have cap := (finiteBase_fullEndpoint_dimension M finite p v).1
  have dim : affineDim (fullEndpointFiber M p v)=3 := (affineDim_le_of_dimAtMost cap).antisymm high
  by_cases erased : M.mapValue p=0 ∧ v=0
  · apply Or.inl
    apply (U.product_mem V z).mpr
    refine ⟨base.symm ▸ erased.1,image.symm ▸ ?_⟩
    change v∈zeroLocus k I
    rw [erased.2]
    exact zeroLocus_vanishingIdeal_le _ ⟨0,M.quadraticValue_origin⟩
  have both := finiteBase_threeEndpoint_nonzero M finite p v dim erased
  have incl (s t : k) := finiteBase_endpointPencil_in_closure (M:=M)
    (fun y _ ↦ affineDim_le_of_dimAtMost (normalForms_finiteBase_fibers M finite y)) p v both.ge s t
  by_cases zero : M.mapValue p=0
  · apply Or.inl
    apply (U.product_mem V z).mpr
    refine ⟨base.symm ▸ zero,image.symm ▸ ?_⟩
    change v∈zeroLocus k (vanishingIdeal k (Set.range M.mapValue))
    simpa only [one_smul,zero_smul,add_zero] using incl 1 0
  exact Or.inr (line _ _ zero incl)

end DimensionGrowth
