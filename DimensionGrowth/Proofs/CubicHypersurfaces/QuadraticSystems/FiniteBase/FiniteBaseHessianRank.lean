/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeHessianPairs
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.General.QuadraticLevelDimension
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeGradientPairs
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeHessianPairs
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame

/-! The finite-base generically finite quaternary system of the endpoint incidence estimates for
quadratic outputs. Above the open of finite fibres the equal-output pairs have dimension four.
Above its complementary divisor the fibre dimension increases by at most one. This recovers the
required Hessian rank strata directly in odd residue characteristic. -/

public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] {t f : ℕ}

/-- Projecting onto the first block adds its dimension bound to the
uniform dimension of the affine slices in the remaining coordinates. -/
theorem incidence_dimension_over_head {m n a d b : ℕ} (Z : Set (Vec k (m+n))) (cz : complexity Z b)
    (S : Set (Vec k m)) (ds : dimAtMost S a) (land : ∀ z∈Z, front (n:=n) z∈S)
    (fib : ∀ x : Vec k m, dimAtMost {v | Fin.append x v∈Z} d) : dimAtMost Z ((a+d : ℕ) : ℤ) := by
  let L := LinearMap.funLeft k k (Fin.castAdd n : Fin m → Fin (m+n))
  have fibre (x : Vec k m) : dimAtMost {z∈Z | L z=x} d := by
    let T := {v : Vec k n | Fin.append x v∈Z}
    let P : Fin (m+n) → Poly k (n+0) := Fin.append (C ∘ x) (fun i ↦ X (i.castAdd 0))
    apply dimAtMost_subset (T:=parametrizedImage T P)
    · rintro z ⟨hz,hx⟩
      have recover : Fin.append x (back (m:=m) z)=z := (congrArg (fun u ↦ Fin.append u (back (m:=m) z)) hx.symm).trans Fin.append_castAdd_natAdd
      refine ⟨back (m:=m) z,(congrArg (·∈Z) recover).mpr hz,Fin.elim0,funext fun i ↦ ?_⟩
      cases i using Fin.addCases with
      | left i => simp [P,←congrFun hx i]; rfl
      | right i => simp [P,back]
    · apply dimAtMost_of_affineDim_le
      exact (parametrizedImage_dimension T P).trans (by simpa only [Nat.cast_zero,add_zero] using affineDim_le_of_dimAtMost (fib x))
  have base : L '' Z ⊆ S := fun _ ⟨z,hz,eq⟩ ↦ eq ▸ land z hz
  apply dimAtMost_of_affineDim_le
  exact (linearProjection_fibre_dimension Z ⟨_,cz⟩ L fibre).trans
    (by simpa only [Nat.cast_add] using add_le_add_left ((affineDim_mono base).trans (affineDim_le_of_dimAtMost ds)) (d : WithBot ℕ∞))

namespace NormalForms

/-- Restricting the first endpoint to a constructible base lets one
count all equal-output pairs by its dimension plus the fibre bound. -/
theorem equalPairs_over (M : NormalForms k t f) (S : Set (Vec k t)) {b a d : ℕ}
    (cx : complexity S b) (ds : dimAtMost S a) (fib : ∀ x∈S, dimAtMost (M.fiber (M.mapValue x)) d) :
    dimAtMost {z : Vec k (t+t) | M.mapValue (front z)=M.mapValue (back z) ∧ front (n:=t) z∈S} ((a+d : ℕ):ℤ) := by
  let L := LinearMap.funLeft k k (Fin.castAdd t : Fin t → Fin (t+t))
  obtain ⟨_,eq⟩ := M.outputPairs_constructible
  apply incidence_dimension_over_head _ (eq.inter (complexity_linearPullback L cx)) S ds (fun z hz ↦ hz.2)
  intro x
  by_cases on : x∈S
  · apply dimAtMost_subset _ (fib x on)
    intro y hy
    have pair := hy.1
    change M.mapValue y=M.mapValue x
    simpa only [show front (Fin.append x y)=x from funext (Fin.append_left x y),
      show back (Fin.append x y)=y from funext (Fin.append_right x y)] using pair.symm
  · apply Or.inl
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact on ((show front (Fin.append x y)=x from funext (Fin.append_left x y)) ▸ hy.2)

/-- Above the finite-fibre open the equal-output pairs have dimension at
most four. A nonzero exceptional level adds at most one to a divisor,
while the zero level contributes its own Cartesian square. -/
theorem quaternary_equalPairs_dimension (M : NormalForms k 4 f) (gen : M.genericallyFinite)
    (zero : dimAtMost (M.fiber 0) 2) (small : ∀ y≠0,dimAtMost (M.fiber y) 1) :
    dimAtMost {z : Vec k (4+4) | M.mapValue (front z)=M.mapValue (back z)} 4 := by
  obtain ⟨g,⟨x₀,nz⟩,finite⟩ := gen
  let G := aeval M.outputs g
  have val (x : Vec k 4) : eval x G=eval (M.mapValue x) g := by
    change aeval (R:=k) x (aeval M.outputs g)=_
    rw [comp_aeval_apply,aeval_eq_eval]; rfl
  have nonzero : G≠0 := fun zero ↦ nz (by rw [←val,zero,map_zero])
  let D : Chart k 4 := ⟨[G],[]⟩
  let O : Chart k 4 := ⟨[],[G]⟩
  obtain ⟨_,co⟩ := O.exists_bound
  obtain ⟨_,cd⟩ := D.exists_bound
  have openSet (x) : x∈O.carrier ↔ eval (M.mapValue x) g≠0 := by simp [O,Chart.carrier,val]
  have closedSet (x) : x∈D.carrier ↔ eval (M.mapValue x) g=0 := by simp [D,Chart.carrier,val]
  have do' : dimAtMost O.carrier 4 := dimAtMost_of_affineDim_le _ ((affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ _))
  have dd : dimAtMost D.carrier 3 := by simpa [D,Chart.carrier] using hypersurface_dimAtMost nonzero
  have a := M.equalPairs_over _ (Chart.complexity_carrier co) do' (d:=0) (fun x hx ↦ dimAtMost_zero_of_finite (finite _ ((openSet x).mp hx)))
  let Z : Chart k 4 := ⟨List.ofFn M.outputs,[]⟩
  have carrier : Z.carrier=M.fiber 0 := by
    ext x
    simp [Z,Chart.carrier,NormalForms.fiber,NormalForms.mapValue,funext_iff]
  obtain ⟨bz,hz⟩ := Z.exists_bound
  have zc : complexity (M.fiber 0) (4+bz+1) := carrier ▸ Chart.complexity_carrier hz
  obtain ⟨_,complement⟩ := constructibleComplement_bound 4 (4+bz+1)
  have b := M.equalPairs_over (D.carrier ∩ (M.fiber 0)ᶜ)
    ((Chart.complexity_carrier cd).inter (complement k _ zc))
    (dimAtMost_subset Set.inter_subset_left dd) (d:=1) (fun x hx ↦ small _ hx.2)
  have c := M.equalPairs_over (M.fiber 0) zc zero (d:=2) (fun x hx ↦ by
    rw [show M.mapValue x=0 from hx]
    exact zero)
  apply dimAtMost_subset _ (dimAtMost_union a (dimAtMost_union b c))
  intro z eq
  by_cases van : eval (M.mapValue (front (n:=4) z)) g=0
  · by_cases atZero : M.mapValue (front (n:=4) z)=0
    · exact Or.inr (Or.inr ⟨eq,atZero⟩)
    · exact Or.inr (Or.inl ⟨eq,(closedSet _).mpr van,atZero⟩)
  · exact Or.inl ⟨eq,(openSet _).mpr van⟩

theorem finiteBase_equalPairs_dimension (M : NormalForms k 4 f) (gen : M.genericallyFinite) (base : M.base.Finite) :
    dimAtMost {z : Vec k (4+4) | M.mapValue (front z)=M.mapValue (back z)} 4 :=
  M.quaternary_equalPairs_dimension gen
    (dimAtMost_of_affineDim_le _ ((affineDim_le_of_dimAtMost (normalForms_finiteBase_fibers M base 0)).trans (by norm_num)))
    (fun y _ ↦ normalForms_finiteBase_fibers M base y)

variable [NeZero (2:k)]

/-- Polarization sends a tangent-kernel pair linearly and injectively
to a pair of equal quadratic outputs in the same ground field. -/
theorem jacobianRank_dimension_of_equalPairs (M : NormalForms k 4 f)
    (pairs : dimAtMost {z : Vec k (4+4) | M.mapValue (front z)=M.mapValue (back z)} 4)
    (g : ℕ) : dimAtMost {p : Vec k 4 | (jacobian M.outputs p).rank≤g} g := by
  let J := splitEndpointCoordinates k 4 4
  let E := (J.trans (chordEquiv k 4)).trans J.symm
  apply M.jacobianRank_dimension_of_kernelPairs _ g
  refine (linearImage_dimension_le _ _ E.toLinearMap E.symm.toLinearMap ?_ (fun z _ ↦ E.symm_apply_apply z)).trans
    (affineDim_le_of_dimAtMost pairs)
  intro z hz
  let p : Vec k 4 := front z
  let u : Vec k 4 := back z
  change M.mapValue (front (Fin.append (p+u) (p-u)))=M.mapValue (back (Fin.append (p+u) (p-u)))
  rw [show front (Fin.append (p+u) (p-u))=p+u from funext (Fin.append_left (p+u) (p-u)),
    show back (Fin.append (p+u) (p-u))=p-u from funext (Fin.append_right (p+u) (p-u))]
  have chord := M.quadraticValue_chord p u
  rwa [show jacobian M.outputs p *ᵥ u=0 from hz,smul_zero,sub_eq_zero] at chord

theorem finiteBase_jacobianRank_dimension (M : NormalForms k 4 f) (gen : M.genericallyFinite) (base : M.base.Finite)
    (g : ℕ) : dimAtMost {p : Vec k 4 | (jacobian M.outputs p).rank≤g} g :=
  M.jacobianRank_dimension_of_equalPairs (M.finiteBase_equalPairs_dimension gen base) g

/-- In ten variables the complete Hessian-kernel-pair incidence has
dimension at most thirteen, even at a nonempty finite projective base. -/
theorem finiteBase_hessianPairs_dimension {F : Poly k 10} (M : NormalForms k 4 6)
    (model : M.hasModel F) (hom : F.IsHomogeneous 3) (gen : M.genericallyFinite) (base : M.base.Finite) :
    dimAtMost (hessianKernelPairs F) 13 := by
  apply M.hessianPairs_dimension_of_gradientPairs model hom
  apply M.gradientPairs_dimension_of_outputPairs 1
  intro g
  obtain ⟨b,cap⟩ := M.outputRank_lt_constructible (g+1)
  let S := {p : Vec k 4 | (jacobian M.outputs p).rank≤g}
  have cx : complexity S b := by
    convert cap using 1
    ext p
    change (jacobian M.outputs p).rank≤g ↔ (jacobian M.outputs p).rank<g+1
    omega
  exact M.equalPairs_over S cx (M.finiteBase_jacobianRank_dimension gen base g)
    (fun x _ ↦ normalForms_finiteBase_fibers M base (M.mapValue x))

end NormalForms
end DimensionGrowth
