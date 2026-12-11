/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldQuadricContact
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! A singular linear space leaving a prescribed subspace meets it
on the boundary of a principal open of the singular cone. Cutting that
boundary and normalizing the vertex in the opposite summand bound the
dimension of the resulting secants. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ}

omit [IsAlgClosed k] in
private theorem vanishingIdeal_closure (U : Set (Vec k n)) :
    vanishingIdeal k (zeroLocus k (vanishingIdeal k U))=vanishingIdeal k U :=
  (vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le U)).antisymm (le_vanishingIdeal_zeroLocus _)

/-- The zero boundary of a polynomial which is nowhere zero on U has
dimension strictly below that of U, also for a reducible closure. -/
theorem principalOpen_boundary_dimension (U : Set (Vec k n)) (D : Poly k n)
    (nonzero : ∀ x∈U,eval x D≠0) {d : ℕ} (cap : dimAtMost U (d+1:ℕ)) :
    dimAtMost {x∈zeroLocus k (vanishingIdeal k U) | eval x D=0} d := by
  let T := {x∈zeroLocus k (vanishingIdeal k U) | eval x D=0}
  let I := vanishingIdeal k U
  let J := vanishingIdeal k T
  have sub : I≤J := fun p hp x hx ↦ hx.1 p hp
  have regular : Ideal.Quotient.mk I D∈nonZeroDivisors (Poly k n ⧸ I) := by
    apply mem_nonZeroDivisors_iff_left.mpr
    intro z zero
    obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [←map_mul,Ideal.Quotient.eq_zero_iff_mem] at zero
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    intro x hx
    exact (mul_eq_zero.mp ((map_mul (eval x) D w).symm.trans (zero x hx))).resolve_left (nonzero x hx)
  have drop := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor sub) (Ideal.Quotient.factor_surjective sub)
    regular (show Ideal.Quotient.mk J D=0 from Ideal.Quotient.eq_zero_iff_mem.mpr (fun _ h ↦ h.2))
  change affineDim T+1≤affineDim U at drop
  rcases dimAtMost_of_affineDim_le T ((affineDim_mono (Set.subset_univ T)).trans_eq (affineDim_univ _)) with em | ⟨e,eq,_⟩
  · exact Or.inl em
  · have le := drop.trans (affineDim_le_of_dimAtMost (d:=d+1) cap)
    rw [eq] at le
    have bd : e+1≤d+1 := by exact_mod_cast le
    exact Or.inr ⟨e,eq,by exact_mod_cast Nat.le_of_succ_le_succ bd⟩

omit [IsAlgClosed k] in
private theorem chartClosure (T : Set (Vec k n)) : ∃ U : Chart k n,U.carrier=zeroLocus k (vanishingIdeal k T) := by
  classical
  obtain ⟨E,span⟩ := (vanishingIdeal k T).fg_of_isNoetherianRing
  refine ⟨⟨E.toList,[]⟩,?_⟩
  rw [←span,zeroLocus_span]
  ext x
  simp [Chart.carrier,aeval_eq_eval]

/-- Addition of two sets has dimension at most the sum of their
dimensions, using their affine closures to apply the product bound. -/
theorem vectorSum_dimension (T W : Set (Vec k n)) {d e : ℕ} (ht : dimAtMost T d) (hw : dimAtMost W e) :
    dimAtMost {x | ∃ t∈T,∃ w∈W,t+w=x} (d+e:ℕ) := by
  obtain ⟨U,eqU⟩ := chartClosure T
  obtain ⟨V,eqV⟩ := chartClosure W
  have close (X : Set (Vec k n)) : affineDim (zeroLocus k (vanishingIdeal k X))=affineDim X := by
    rw [affineDim,vanishingIdeal_closure]; rfl
  have hU : dimAtMost U.carrier d := dimAtMost_of_affineDim_le _ (by rw [eqU,close]; exact affineDim_le_of_dimAtMost ht)
  have hV : dimAtMost V.carrier e := dimAtMost_of_affineDim_le _ (by rw [eqV,close]; exact affineDim_le_of_dimAtMost hw)
  let f (i : Fin n) : Poly k ((n+n)+0) := X ((i.castAdd n).castAdd 0)+X ((i.natAdd n).castAdd 0)
  have incl : {x | ∃ t∈T,∃ w∈W,t+w=x} ⊆ parametrizedImage (U.product V).carrier f := by
    rintro _ ⟨t,tm,w,wm,rfl⟩
    refine ⟨Fin.append t w,(U.product_mem V _).mpr ?_,0,?_⟩
    · rw [eqU,eqV]
      simpa only [Function.comp_def,Fin.append_left,Fin.append_right] using
        And.intro (zeroLocus_vanishingIdeal_le T tm) (zeroLocus_vanishingIdeal_le W wm)
    · funext i
      simp only [f,map_add,eval_X,Fin.append_left,Fin.append_right,Pi.add_apply]
  apply dimAtMost_of_affineDim_le
  exact (affineDim_mono incl).trans ((parametrizedImage_dimension _ f).trans (by
    simpa only [Nat.cast_zero,add_zero] using affineDim_le_of_dimAtMost (U.product_dimension V hU hV)))

/-- Singular vectors on S carried by a linear singular space not
contained in S occupy at most four affine dimensions. -/
theorem sevenfold_linearSingularBoundary {F : Poly k 9} (small : affineDim (singularCone F)≤5)
    (S : Submodule k (Vec k 9)) (N : Vec k 9 →ₗ[k] Vec k 3) (ker : N.ker=S) :
    ∃ B : Set (Vec k 9),dimAtMost B 4 ∧ ∀ W : Submodule k (Vec k 9),
      (W : Set _)⊆singularCone F → ¬W≤S → ∀ z∈W,z∈S → z∈B := by
  let D (i : Fin 3) := functionalPolynomial ((LinearMap.proj i).comp N)
  have val (i : Fin 3) (x : Vec k 9) : eval x (D i)=N x i := eval_functionalPolynomial ..
  let U (i : Fin 3) := {z∈singularCone F | eval z (D i)≠0}
  let B (i : Fin 3) := {z∈zeroLocus k (vanishingIdeal k (U i)) | eval z (D i)=0}
  have bound (i) : dimAtMost (B i) 4 := principalOpen_boundary_dimension (U i) (D i) (fun _ h ↦ h.2)
    (dimAtMost_of_affineDim_le _ ((affineDim_mono (show U i⊆singularCone F from fun _ h ↦ h.1)).trans small))
  refine ⟨⋃ i,B i,dimAtMost_iUnion_fin B bound,?_⟩
  intro W inside outside z zw zs
  obtain ⟨b,bw,bs⟩ := Set.not_subset.mp outside
  obtain ⟨i,bi⟩ := Function.ne_iff.mp (show N b≠0 from fun eq ↦ bs (ker ▸ show b∈N.ker from eq))
  have wp : 1≤finrank k W := Submodule.one_le_finrank_iff.mpr (fun eq ↦ bs (by rw [show b=0 from (Submodule.mem_bot k).mp (eq ▸ bw)]; exact S.zero_mem))
  have prime := (subspaceIdeal_dimension W (d:=finrank k W-1) (by omega)).1.2.1
  have kz : z∈N.ker := ker.symm ▸ zs
  refine Set.mem_iUnion.mpr ⟨i,fun P hp ↦ ?_,(val ..).trans (congrFun (LinearMap.mem_ker.mp kz) i)⟩
  have prod : D i*P∈vanishingIdeal k (W:Set (Vec k 9)) := by
    intro t tw
    change eval t (D i*P)=0
    rw [map_mul]
    by_cases zero : eval t (D i)=0
    · rw [zero,zero_mul]
    · rw [show eval t P=0 from hp t ⟨inside tw,zero⟩,mul_zero]
  exact (prime.mem_or_mem prod).elim (fun h ↦ (bi ((val ..).symm.trans (h b bw))).elim) (fun h ↦ h z zw)

end DimensionGrowth
