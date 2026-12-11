/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveSquareSupportRows
import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPolynomialImageGrid
import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericJumpHypersurface
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarKernelPairs

/-! Pull a fixed five-dimensional centred-frequency space back to the
two original scalars, displacement, and physical frequency. -/
public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.NineSquarePlane

theorem physicalSupport {k : Type} [Field k] (F : Poly k 9) (hom : F.IsHomogeneous 3)
    (W : Submodule k (Vec k 9)) (dim : finrank k W≤5) :
    ∃ S : Vec (Alg k) (9+9) → Set (Vec (Alg k) 2),complexity (joint S) (23+120+23*120) ∧
      (∀ s,codimAtLeast {z | s∈S z} 4) ∧ ∀ (z : Vec k (9+9)) (s : Vec k 2),s 0+s 1≠0 →
      back (m:=9) z+(s 0*s 1/(s 0+s 1)) • gradientAt F (front (n:=9) z)∈W →
      geomGrid (S (extendVec (algebraMap k (Alg k)) z)) s := by
  let K := Alg k
  let n := (9+9)+2
  let G := geometric F
  let E := baseSpace W
  let S (z : Vec K (9+9)) := {s : Vec K 2 | s 0+s 1≠0 ∧
    (s 0+s 1) • back (m:=9) z+(s 0*s 1) • gradientAt G (front (n:=9) z)∈E}
  let hid (i : Fin 9) : Fin n := (i.castAdd 9).castAdd 2
  let wid (i : Fin 9) : Fin n := (i.natAdd 9).castAdd 2
  let sid (i : Fin 2) : Fin n := i.natAdd (9+9)
  let D : Poly K n := X (sid 0)+X (sid 1)
  let U : Poly K n := X (sid 0)*X (sid 1)
  let J (i : Fin 9) : Poly K n := D*X (wid i)+U*rename hid (pderiv i G)
  have dD : D.totalDegree≤1 := (totalDegree_add ..).trans (by simp)
  have dU : U.totalDegree≤2 := (totalDegree_mul ..).trans (by simp)
  have gj i : (J i).totalDegree≤4 := (totalDegree_add ..).trans (max_le
    ((totalDegree_mul ..).trans (by rw [totalDegree_X];omega))
    ((totalDegree_mul ..).trans (add_le_add dU ((totalDegree_rename_le ..).trans
      (show (pderiv i G).IsHomogeneous 2 from (hom.map _).pderiv).totalDegree_le))))
  have equal : joint S={y | eval y D≠0} ∩ (topTwistChartMap J ⁻¹' (E : Set _)) := by
    ext y
    change _ ↔ eval y D≠0 ∧ (fun i ↦ eval y (J i))∈E
    simp only [J,D,U,eval_add,eval_mul,eval_X,eval_rename]
    rfl
  have cx : complexity (joint S) (23+120+23*120) := equal ▸ (Fourier.principalCut_complexity D dD).inter
    (topTwistChart_preimageComplexity J gj (quadricZeroCentre_linearSpace_complexity E))
  refine ⟨S,cx,?_,?_⟩
  · intro s
    by_cases ns : s 0+s 1≠0
    swap
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ ns h.1)
    let V := {z | s∈S z}
    let swap : Fin ((9+9)+2) → Fin (2+(9+9)) := Fin.append (Fin.natAdd 2) (Fin.castAdd (9+9))
    have small : complexity V (20+(23+120+23*120)) := by
      have slice := (cx.pullCoordinates swap).fibre s
      convert slice using 1
      ext z
      have seq : (Fin.append s z) ∘ swap=Fin.append z s := by funext i;cases i using Fin.addCases <;> simp [swap]
      change s∈S z ↔ ((Fin.append s z) ∘ swap)∈joint S
      rw [seq]
      change _ ↔ back (m:=18) (Fin.append z s)∈S (front (n:=2) (Fin.append z s))
      rw [show back (m:=18) (Fin.append z s)=s from funext (Fin.append_right _ _),
        show front (n:=2) (Fin.append z s)=z from funext (Fin.append_left _ _)]
    have dv := incidence_dimension_over_head (m:=9) (n:=9) (a:=9) (d:=5) V small Set.univ
      (dimAtMost_of_affineDim_le _ (affineDim_univ 9).le) (fun _ _ ↦ Set.mem_univ _) (fun h ↦ ?_)
    · exact Or.inr ⟨by decide,affineDim_le_of_dimAtMost dv⟩
    let t := (s 0*s 1) • gradientAt G h
    let P (i : Fin 9) : Poly K (9+0) := C ((s 0+s 1)⁻¹)*(X (i.castAdd 0)-C (t i))
    apply dimAtMost_subset (T:=parametrizedImage (E : Set _) P)
    · intro w hit
      have hv := hit.2
      change (s 0+s 1) • back (m:=9) (Fin.append h w)+(s 0*s 1) • gradientAt G (front (n:=9) (Fin.append h w))∈E at hv
      rw [show back (m:=9) (Fin.append h w)=w from funext (Fin.append_right _ _),
        show front (n:=9) (Fin.append h w)=h from funext (Fin.append_left _ _)] at hv
      refine ⟨_,hv,0,funext fun i ↦ ?_⟩
      simp [P,t,ns,-Fin.castAdd_zero]
    · apply dimAtMost_of_affineDim_le _ ((parametrizedImage_dimension _ P).trans ?_)
      rw [Nat.cast_zero,add_zero,subspace_affineDim,baseSpace_finrank]
      exact_mod_cast dim
  intro z s ns mem
  let η := algebraMap k K
  have scaled := W.smul_mem (s 0+s 1) mem
  rw [smul_add,smul_smul,show (s 0+s 1)*(s 0*s 1/(s 0+s 1))=s 0*s 1 by field_simp] at scaled
  have lifted : extendVec η _∈E := Submodule.subset_span ⟨_,scaled,rfl⟩
  refine ⟨(show η (s 0)+η (s 1)≠0 by rw [←map_add];exact (map_ne_zero η).mpr ns),?_⟩
  convert lifted using 1
  funext i
  change (η (s 0)+η (s 1))*η (back (m:=9) z i)+(η (s 0)*η (s 1))*
    eval (extendVec η (front (n:=9) z)) (pderiv i (MvPolynomial.map η F))=η (_+_)
  change _=η ((s 0+s 1)*back (m:=9) z i+(s 0*s 1)*eval (front (n:=9) z) (pderiv i F))
  rw [pderiv_map,map_add,map_mul,map_mul,map_add,map_mul,MvPolynomial.map_eval]
  rfl

end DimensionGrowth.NineSquarePlane
