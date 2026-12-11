/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricRanks
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantIncidenceCoordinates
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannIncidence
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Two points with equal gradients for a cubic linear in its free
coordinates. Finite quadratic fibres control their normal coordinates.
The differential-rank stratum pays for the nullity in the free coordinates. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth.NormalForms

variable {k : Type} [Field k] {t f : ℕ}

def gradientPairs (M : NormalForms k t f) : Set (Vec k ((f+f)+(t+t))) :=
  {z | let ab : Vec k (f+f) := front z
       let xy : Vec k (t+t) := back z
       let x : Vec k t := front xy
       let y : Vec k t := back xy
       M.mapValue x = M.mapValue y ∧
         (jacobian M.outputs x)ᵀ *ᵥ front ab + gradientAt M.residual x =
           (jacobian M.outputs y)ᵀ *ᵥ back ab + gradientAt M.residual y}

private theorem outputPairs_constructible (M : NormalForms k t f) :
    ∃ b, complexity {xy : Vec k (t+t) | M.mapValue (front xy)=M.mapValue (back xy)} b := by
  let P (i : Fin f) := rename (Fin.castAdd t) (M.outputs i) - rename (Fin.natAdd t) (M.outputs i)
  let U : Chart k (t+t) := ⟨List.ofFn P,[]⟩
  obtain ⟨b,hb⟩ := U.exists_bound
  refine ⟨t+t+b+1,?_⟩
  convert Chart.complexity_carrier hb using 1
  ext z
  simp [U,P,Chart.carrier,eval_rename,funext_iff,NormalForms.mapValue,sub_eq_zero,Function.comp_def,
    -Fin.natAdd_eq_addNat]
  rfl

private theorem gradientPairs_constructible (M : NormalForms k t f) : ∃ b, complexity M.gradientPairs b := by
  let ix (j : Fin t) := (j.castAdd t).natAdd (f+f)
  let iy (j : Fin t) := (j.natAdd t).natAdd (f+f)
  let ia (j : Fin f) := (j.castAdd f).castAdd (t+t)
  let ib (j : Fin f) := (j.natAdd f).castAdd (t+t)
  let value (i : Fin f) := rename ix (M.outputs i)-rename iy (M.outputs i)
  let D (coords : Fin t → Fin ((f+f)+(t+t))) (free : Fin f → Fin ((f+f)+(t+t))) (j : Fin t) :=
    (∑ i, rename coords (pderiv j (M.outputs i))*X (free i)) + rename coords (pderiv j M.residual)
  let U : Chart k ((f+f)+(t+t)) := ⟨List.ofFn value ++ List.ofFn (fun j ↦ D ix ia j-D iy ib j),[]⟩
  obtain ⟨b,hb⟩ := U.exists_bound
  refine ⟨(f+f+(t+t))+b+1,?_⟩
  convert Chart.complexity_carrier hb using 1
  ext z
  simp only [gradientPairs,U,Chart.carrier,Set.mem_ofPred_eq,List.forall_mem_append,
    List.forall_mem_ofFn_iff,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    value,D,map_sub,sub_eq_zero,map_add,map_sum,map_mul,eval_X,eval_rename,funext_iff]
  rfl

private theorem outputRank_lt_constructible (M : NormalForms k t f) (g : ℕ) :
    ∃ b, complexity {x : Vec k t | (jacobian M.outputs x).rank<g} b := by
  let A : Matrix (Fin f) (Fin t) (Poly k t) := Matrix.of fun i j ↦ pderiv j (M.outputs i)
  obtain ⟨b,rank⟩ := polynomialMatrix_rankLt_complexity t f t g 1
  exact ⟨b,rank k A (fun i j ↦ (show (pderiv j (M.outputs i)).IsHomogeneous 1 from (M.quadratic i).pderiv).totalDegree_le)⟩

private theorem outputRank_eq_constructible [IsAlgClosed k] (M : NormalForms k t f) (g : ℕ) :
    ∃ b, complexity {x : Vec k t | (jacobian M.outputs x).rank=g} b := by
  obtain ⟨b,upper⟩ := M.outputRank_lt_constructible (g+1)
  obtain ⟨a,lower⟩ := M.outputRank_lt_constructible g
  obtain ⟨c,complement⟩ := constructibleComplement_bound t a
  refine ⟨b+c+b*c,?_⟩
  convert upper.inter (complement k _ lower) using 1
  ext x
  change _ = g ↔ _ < g+1 ∧ ¬_ < g
  omega

private def firstNormal (k : Type) [Field k] (t f : ℕ) : Vec k ((f+f)+(t+t)) →ₗ[k] Vec k t :=
  (LinearMap.funLeft k k (Fin.castAdd t)).comp (LinearMap.funLeft k k (Fin.natAdd (f+f)))

variable [IsAlgClosed k] [NeZero (2:k)]

/-- The ordered normal coordinates with the same output, when the
first has Jacobian rank at most g, form a set of dimension at most g. -/
theorem baseFree_outputPairs_dimension (M : NormalForms k t f) (free : M.base=∅) (g : ℕ) :
    dimAtMost {xy : Vec k (t+t) | M.mapValue (front xy)=M.mapValue (back xy) ∧
      (jacobian M.outputs (front xy)).rank≤g} g := by
  let head : Vec k (t+t) →ₗ[k] Vec k t := LinearMap.funLeft k k (Fin.castAdd t)
  let S := {xy : Vec k (t+t) | M.mapValue (front xy)=M.mapValue (back xy) ∧
    (jacobian M.outputs (front xy)).rank≤g}
  obtain ⟨a,c⟩ := M.outputRank_lt_constructible (g+1)
  obtain ⟨b,v⟩ := M.outputPairs_constructible
  have cx : ∃ b, complexity S b := by
    refine ⟨b+(t+t+a)+b*(t+t+a),?_⟩
    convert v.inter (complexity_linearPullback head c) using 1
    ext x
    change _ ∧ _ ≤ g ↔ _ ∧ _ < g+1
    exact and_congr_right' Nat.lt_succ_iff.symm
  let E (j : Fin t) : Poly k (t+t) := X (j.castAdd t)
  have headEval (z : Vec k (t+t)) : (fun i ↦ eval z (E i))=front (n:=t) z :=
    funext fun i ↦ eval_X (i.castAdd t)
  have fib (x : Vec k t) : dimAtMost {z : Vec k (t+t) | z∈S ∧ ∀ i,eval z (E i)=x i} 0 := by
    apply dimAtMost_zero_of_finite
    apply ((M.baseFree_fibre_finite free (M.mapValue x)).image (Fin.append x)).subset
    intro z hz
    have fixed : front (n:=t) z=x := (headEval z).symm.trans (funext hz.2)
    refine ⟨back (m:=t) z,?_,?_⟩
    · change M.mapValue (back (m:=t) z)=M.mapValue x
      exact hz.1.1.symm.trans (congrArg M.mapValue fixed)
    · exact (congrArg (fun u ↦ Fin.append u (back (m:=t) z)) fixed.symm).trans Fin.append_castAdd_natAdd
  have projected :
      (fun z i ↦ eval z (E i)) '' S ⊆ {x : Vec k t | (jacobian M.outputs x).rank≤g} := by
    rintro _ ⟨z,hz,rfl⟩
    change (jacobian M.outputs (fun i ↦ eval z (E i))).rank≤g
    rw [headEval z]
    exact hz.2
  have dim := constructible_fibre_dimension S cx E fib
  rw [Nat.cast_zero,add_zero] at dim
  exact dimAtMost_of_affineDim_le S (dim.trans ((affineDim_mono projected).trans
    (affineDim_le_of_dimAtMost (M.baseFree_jacobianRank_dimension free g))))

omit [NeZero (2:k)] in
/-- Fixing the Jacobian rank pays for that many independent affine
equations in the free coordinates of a pair with equal gradients. -/
theorem gradientPairs_dimension_of_normalLoci (M : NormalForms k t f) (s : ℕ)
    (S : ℕ → Set (Vec k (t+t)))
    (land : ∀ z∈M.gradientPairs,back (m:=f+f) z∈S (jacobian M.outputs (front (n:=t) (back (m:=f+f) z))).rank)
    (outputs : ∀ g, dimAtMost (S g) ((g+s : ℕ) : ℤ)) :
    dimAtMost M.gradientPairs ((f+f+s : ℕ) : ℤ) := by
  let R (g : Fin (f+1)) := M.gradientPairs ∩ (firstNormal k t f ⁻¹' {x | (jacobian M.outputs x).rank=g.val})
  have piece (g : Fin (f+1)) : dimAtMost (R g) ((f+f+s : ℕ) : ℤ) := by
    obtain ⟨_,cx⟩ := M.gradientPairs_constructible
    obtain ⟨_,rk⟩ := M.outputRank_eq_constructible g.val
    have cxR := cx.inter (complexity_linearPullback (firstNormal k t f) rk)
    have size : (g.val+s)+(f+f-g.val)=f+f+s := by omega
    suffices dim : dimAtMost (R g) (((g.val+s)+(f+f-g.val) : ℕ) : ℤ) by simpa only [size] using dim
    apply incidence_dimension_over_tail (R g) ⟨_,cxR⟩ (S g.val) (outputs g.val)
      (fun z hz ↦ (show (jacobian M.outputs (firstNormal k t f z)).rank=g.val from hz.2) ▸ land z hz.1)
    intro xy
    let x : Vec k t := front xy
    let y : Vec k t := back xy
    by_cases h : (jacobian M.outputs x).rank=g.val
    swap
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun ab hz ↦ h (by
        have rb : back (Fin.append ab xy)=xy := funext (Fin.append_right ab xy)
        have rank := hz.2
        change (jacobian M.outputs (front (back (m:=f+f) (n:=t+t) (Fin.append ab xy)))).rank=g.val at rank
        simpa only [rb] using rank))
    let A := (jacobian M.outputs x)ᵀ.mulVecLin
    let B := (jacobian M.outputs y)ᵀ.mulVecLin
    let L : Vec k (f+f) →ₗ[k] Vec k t :=
      A.comp (LinearMap.funLeft k k (Fin.castAdd f))-B.comp (LinearMap.funLeft k k (Fin.natAdd f))
    have contains : A.range≤L.range := by
      rintro _ ⟨a,rfl⟩
      refine ⟨Fin.append a 0,?_⟩
      change A (front (Fin.append a 0))-B (back (Fin.append a 0))=_
      rw [show front (Fin.append a (0:Vec k f))=a from funext (Fin.append_left a _),
        show back (Fin.append a (0:Vec k f))=0 from funext (Fin.append_right a _),map_zero,sub_zero]
    have lo := Submodule.finrank_mono contains
    rw [show finrank k A.range=(jacobian M.outputs x).rank from
      (finrank_range_mulVecLin _).trans (rank_transpose _),h] at lo
    have total := L.finrank_range_add_finrank_ker
    rw [finrank_fin_fun] at total
    have full : finrank k L.range+finrank k L.ker=f+f := total
    have bound : finrank k L.ker≤f+f-g.val := (Nat.eq_sub_of_add_eq' full).le.trans (Nat.sub_le_sub_left lo (f+f))
    let offset := gradientAt M.residual y-gradientAt M.residual x
    have sub : {ab | Fin.append ab xy∈R g} ⊆ {ab | L ab=offset} := by
      intro ab hab
      have eq := hab.1.2
      change _ + gradientAt M.residual (front (back (Fin.append ab xy))) =
        _ + gradientAt M.residual (back (back (Fin.append ab xy))) at eq
      rw [show back (Fin.append ab xy)=xy from funext (Fin.append_right ab xy),
        show front (Fin.append ab xy)=ab from funext (Fin.append_left ab xy)] at eq
      change A (front ab)-B (back ab) = gradientAt M.residual y-gradientAt M.residual x
      exact sub_eq_sub_iff_add_eq_add.mpr (eq.trans (add_comm ..))
    apply dimAtMost_of_affineDim_le
    exact (affineDim_mono sub).trans ((affineDim_le_of_dimAtMost (affineLinearFibre_dimension L offset)).trans
      (by exact_mod_cast bound))
  refine dimAtMost_subset ?_ (dimAtMost_iUnion_fin R piece)
  intro z hz
  let x := firstNormal k t f z
  let g : Fin (f+1) := ⟨(jacobian M.outputs x).rank,Nat.lt_succ_of_le (by simpa using (jacobian M.outputs x).rank_le_height)⟩
  exact Set.mem_iUnion.mpr ⟨g,hz,rfl⟩

omit [NeZero (2:k)] in
/-- Using only the equal-output constraint specializes the normal loci
to the usual Jacobian rank filtration. -/
theorem gradientPairs_dimension_of_outputPairs (M : NormalForms k t f) (s : ℕ)
    (outputs : ∀ g, dimAtMost {z : Vec k (t+t) | M.mapValue (front z)=M.mapValue (back z) ∧
      (jacobian M.outputs (front (n:=t) z)).rank≤g} ((g+s : ℕ) : ℤ)) :
    dimAtMost M.gradientPairs ((f+f+s : ℕ) : ℤ) :=
  M.gradientPairs_dimension_of_normalLoci s (fun g ↦ {z : Vec k (t+t) |
    M.mapValue (front z)=M.mapValue (back z) ∧ (jacobian M.outputs (front (n:=t) z)).rank≤g})
    (fun _ hz ↦ ⟨hz.1,le_rfl⟩) outputs

/-- The equal-gradient incidence of a free-linear cubic with f
independent, base-point-free quadratic outputs has dimension at most 2f. -/
theorem baseFree_gradientPairs_dimension (M : NormalForms k t f) (free : M.base=∅) :
    dimAtMost M.gradientPairs ((f+f : ℕ) : ℤ) :=
  M.gradientPairs_dimension_of_outputPairs 0 (M.baseFree_outputPairs_dimension free)

end DimensionGrowth.NormalForms
