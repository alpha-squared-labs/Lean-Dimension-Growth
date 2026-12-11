/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularDenseScalarSupport
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! The map from the original pair of scalar parameters to the gradient
scale has one-dimensional level sets. A two-dimensional fibre of constant
regular phases therefore meets infinitely many gradient scales. -/
public noncomputable section
open Matrix MvPolynomial Module
open scoped Classical
namespace DimensionGrowth.NineRegular
variable {K : Type} [Field K]

def scalarScale (s : Vec K 2) : K := s 0*s 1*(1-s 1)

/-- Finite sets of gradient scales have preimages of dimension at most one.
No constructibility of the scalar-pair set is needed. -/
theorem scalarScale_finiteImage_dimension [Infinite K] [NeZero (2:K)] (S : Set (Vec K 2))
    (finite : (scalarScale '' S).Finite) : dimAtMost S 1 := by
  let P (u : K) : Poly K 2 := X 0*X 1*(1-X 1)-C u
  have val (u : K) (s : Vec K 2) : eval s (P u)=scalarScale s-u := by simp [P,scalarScale]
  have nz (u : K) : P u ≠ 0 := by
    intro zero
    have both (s : Vec K 2) : scalarScale s=u := sub_eq_zero.mp ((val u s).symm.trans (by rw [zero,map_zero]))
    have uz : u=0 := (both 0).symm.trans (by simp [scalarScale])
    have nn := both ![1,2]
    rw [uz] at nn
    change 1*2*(1-2:K)=0 at nn
    exact NeZero.ne (2:K) (by linear_combination -nn)
  let F := ∏ u∈finite.toFinset,P u
  have nf : F≠0 := Finset.prod_ne_zero_iff.mpr fun u _ ↦ nz u
  apply dimAtMost_subset _ (hypersurface_dimAtMost (d:=1) nf)
  intro s hs
  change eval s F=0
  rw [show F=∏ u∈finite.toFinset,P u from rfl,map_prod]
  exact Finset.prod_eq_zero (finite.mem_toFinset.mpr (Set.mem_image_of_mem scalarScale hs))
    ((val _ _).trans (sub_self _))

theorem scalarScale_infinite_of_full [Infinite K] [NeZero (2:K)] (S : Set (Vec K 2))
    (full : affineDim S=2) : (scalarScale '' S).Infinite := by
  intro finite
  have le := affineDim_le_of_dimAtMost (d:=1) (scalarScale_finiteImage_dimension S finite)
  rw [full] at le
  exact (by decide : ¬(2:WithBot ℕ∞)≤1) le

/-- The actual constant phase on the regular nonopposite scalar-pair open,
with both original deleted endpoints, at the original shift and frequency. -/
def constantPairFibre (F : Poly K (6+3)) (M : Mat K 6) (B : Fin 6 → Poly K 2) (c : Poly K 3)
    (h w : Vec K (6+3)) : Set (Vec K 2) :=
  let p := back (m:=6) h 0
  let v := (2:K)⁻¹ • front (n:=3) w
  let d := (2:K)⁻¹ • front (n:=3) (gradientAt F h)
  let l := back (m:=6) w
  let g := back (m:=6) (gradientAt F h)
  {s | scalarScale s≠0 ∧ ∃ a : K, ∀ t : Vec K 3, momentMask (s 1) p t →
    s 0*eval t c+dot (l+scalarScale s • g) t-
      quad M⁻¹ (fun i ↦ s 0*eval ![t 1,t 2] (B i)+(v+scalarScale s • d) i)/(s 0*t 0)=a}

/-- Any full-dimensional scalar stratum on which the actual phase is
constant projects into the fixed codimension-seven displacement-frequency set. -/
theorem fullConstantPairFibre_mem [Infinite K] [NeZero (2:K)] [NeZero (3:K)] {F : Poly K (6+3)}
    (hom : F.IsHomogeneous 3) (M : Mat K 6) (sym : M.IsSymm)
    (B : Fin 6 → Poly K 2) (hb : ∀ i,(B i).IsHomogeneous 2) (c : Poly K 3) (hc : c.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=t 0*quad M x+2*dot (fun i ↦ eval ![t 1,t 2] (B i)) x+eval t c)
    (h w : Vec K (6+3)) (S : Set (Vec K 2)) (full : affineDim S=2) (inside : S⊆constantPairFibre F M B c h w) :
    Fin.append h w∈denseScalarSupport M B := by
  apply denseConstantScales_mem hom M sym B hb c hc model h w _ (scalarScale_infinite_of_full S full)
  rintro u ⟨s,hs,rfl⟩
  obtain ⟨unit, a, flat⟩ := inside hs
  exact ⟨s 0,s 1,a,left_ne_zero_of_mul (left_ne_zero_of_mul unit),rfl,flat⟩

end DimensionGrowth.NineRegular
