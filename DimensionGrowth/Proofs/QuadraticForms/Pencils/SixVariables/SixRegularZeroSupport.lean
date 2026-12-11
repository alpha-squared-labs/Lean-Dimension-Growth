/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilZeroCentreSupports
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.TangentCurveSections
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularPencilCentre
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianWitness

/-! Uniform images of hypersurfaces in the original sixteen shift and
frequency coordinates. The middle zero-centre row uses the flat ratio
equation on the eleven coordinates (h,U,l). -/
public noncomputable section
open Matrix MvPolynomial Module
open scoped Classical
namespace DimensionGrowth.SixRegular.ZeroCentre
variable {k : Type} [Field k]

theorem imageSupport (m : ℕ) (size : m≤16) :
    ∃ B : ℕ, ∀ (k : Type) [Field k] (f : Poly k (m+1)) (out : Fin 16 → Poly k (m+1)),
      f≠0 → f.totalDegree≤10 → (∀ i,(out i).totalDegree≤10) →
      ∃ S : Set (Vec (Alg k) 16),complexity S B ∧ codimAtLeast S (16-m) ∧
        ∀ y : Vec k (m+1),eval y f=0 → geomGrid S (fun i ↦ eval y (out i)) := by
  obtain ⟨B,images⟩ := parametrizedImage_complexity (m+1) 0 16 ((m+1)+10+1) 10
  refine ⟨B,?_⟩
  intro k _ f out nz deg degrees
  let ι := algebraMap k (Alg k)
  let cut : Chart (Alg k) (m+1) := ⟨[geometric f],[]⟩
  let G i := geometric (out i)
  have degree (P : Poly k (m+1)) : (geometric P).totalDegree=P.totalDegree := by
    change (map ι P).totalDegree=P.totalDegree
    unfold totalDegree
    rw [MvPolynomial.support_map_of_injective P ι.injective]
  have dc := (degree f).le.trans deg
  have bounded : cut.bounded 10 := by simp [cut,Chart.bounded,dc]
  have dim := hypersurface_dimAtMost (d:=m) ((map_ne_zero_iff _ (MvPolynomial.map_injective ι ι.injective)).mpr nz)
  have mem (y : Vec (Alg k) (m+1)) : y∈cut.carrier ↔ eval y (geometric f)=0 := by simp [cut,Chart.carrier]
  have bound : affineDim cut.carrier≤(m : WithBot ℕ∞) :=
    (affineDim_mono (fun y h ↦ (mem y).mp h)).trans (affineDim_le_of_dimAtMost dim)
  let S := parametrizedImage (a:=0) cut.carrier G
  refine ⟨S,images (Alg k) cut.carrier G (Chart.complexity_carrier bounded)
    (fun i ↦ (degree (out i)).le.trans (degrees i)),Or.inr ⟨by omega,?_⟩,?_⟩
  · have d := parametrizedImage_dimension (a:=0) cut.carrier G
    simpa [Nat.sub_sub_self size] using d.trans (by simpa using bound : affineDim cut.carrier+(0:ℕ)≤m)
  intro y hy
  let w := extendVec ι y
  have lift (P : Poly k (m+1)) : eval w (geometric P)=ι (eval y P) := (MvPolynomial.map_eval ι y P).symm
  refine ⟨w,(mem _).mpr ((lift f).trans (hy ▸ map_zero ι)),0,?_⟩
  have tail : Fin.append w (0:Vec (Alg k) 0)=w := funext fun i ↦ Fin.append_left .. 
  rw [tail]
  exact funext fun i ↦ lift (out i)

/-- Every vector on a flat, compatible scale belongs to a single
bounded-complexity codimension-six set over the original residue field. -/
theorem flatSupport : ∃ B : ℕ, ∀ (k : Type) [Field k] (F : Poly k 8) (_hom : F.IsHomogeneous 3),
    ∃ S : Set (Vec (Alg k) 16),complexity S B ∧ codimAtLeast S 6 ∧
    ∀ (h w : Vec k 8) (u : k),front (m:=6) (n:=2) w+u • front (m:=6) (n:=2) (gradientAt F h)=0 →
      2*u*eval h F+dot w h=0 → geomGrid S (Fin.append h w) := by
  obtain ⟨B,supports⟩ := Pencil.ZeroCentre.compatibleScaleSupports 6 (by decide)
  refine ⟨B,?_⟩
  intro k _ F hom
  obtain ⟨_,T,_,_,complex,codim,record⟩ := supports k F hom
  exact ⟨T,complex,codim,fun h w u compat ↦ (record h w u compat).2⟩

end DimensionGrowth.SixRegular.ZeroCentre
