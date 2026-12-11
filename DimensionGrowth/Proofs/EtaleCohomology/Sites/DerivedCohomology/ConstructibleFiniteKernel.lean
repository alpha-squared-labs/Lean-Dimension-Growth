/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimension
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.LargeFibres
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarCurveComponents

/-! Finite kernels of surjective group endomorphisms presented by a constructible
correspondence. Each group element may have several parameter representatives. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ}

/-- A correspondence in two copies of a parameter space with finitely many targets
over each source has finitely many sources over at least one target. -/
theorem constructibleRelation_exists_finite_fibre (S : Set (Vec k n)) (nonempty : S.Nonempty)
    (R : Set (Vec k (n+n))) (bounded : ∃ b, complexity R b)
    (source : ∀ z ∈ R, back z ∈ S)
    (finite : ∀ x : Vec k n, {z ∈ R | back z = x}.Finite) :
    ∃ y ∈ S, {x : Vec k n | Fin.append y x ∈ R}.Finite := by
  let p (i : Fin n) : Poly k (n+n) := X (i.natAdd n)
  have h := constructible_fibre_dimension (e := 0) R bounded p fun x ↦
    dimAtMost_zero_of_finite ((finite x).subset fun z hz ↦ ⟨hz.1,funext fun i ↦
      (show eval z (p i) = back z i by simp [p,back]).symm.trans (hz.2 i)⟩)
  have img : (fun z i ↦ eval z (p i)) '' R ⊆ S := by
    rintro _ ⟨z,hz,rfl⟩
    have eq : (fun i ↦ eval z (p i)) = back z := funext fun i ↦ eval_X _
    change (fun i ↦ eval z (p i)) ∈ S
    rw [eq]
    exact source z hz
  have dim : affineDim R ≤ affineDim S :=
    (by simpa only [Nat.cast_zero,add_zero] using h : affineDim R ≤ _).trans (affineDim_mono img)
  rcases dimAtMost_of_affineDim_le S ((affineDim_mono (Set.subset_univ S)).trans_eq (affineDim_univ n)) with
    empty | ⟨d,hd,_⟩
  · exact (nonempty.ne_empty empty).elim
  cases d with
  | zero =>
    obtain ⟨y,hy⟩ := nonempty
    have fin := fourPolar_finite_of_dimZero R (dimAtMost_of_affineDim_le R (dim.trans_eq hd))
    refine ⟨y,hy,(fin.image (back (m := n) (n := n))).subset ?_⟩
    intro x hx
    exact ⟨Fin.append y x,hx,funext fun i ↦ Fin.append_right _ _ _⟩
  | succ d =>
    obtain ⟨b,hb⟩ := bounded
    obtain ⟨_,cover⟩ := largeFibreCover n n b d 0
    obtain ⟨Y,_,small,large⟩ := cover k R hb (dimAtMost_of_affineDim_le R (dim.trans_eq hd))
    have outside : ¬ S ⊆ Y := by
      intro sub
      have le := (affineDim_mono sub).trans (affineDim_le_of_dimAtMost small)
      rw [hd] at le
      exact (Nat.not_succ_le_self d) (by exact_mod_cast le)
    obtain ⟨y,hy,hY⟩ := Set.not_subset.mp outside
    exact ⟨y,hy,fourPolar_finite_of_dimZero _ (Classical.byContradiction fun hj ↦ hY (large hj))⟩

variable {G : Type*} [AddCommGroup G]

/-- A finite-to-one parametrization of an abelian group together with a constructible
graph for a surjective endomorphism suffices to prove that its kernel is finite. -/
theorem finite_kernel_of_constructible_graph (S : Set (Vec k n)) (c : Vec k n → G)
    (covers : ∀ g, ∃ x ∈ S, c x = g) (finite : ∀ g, {x ∈ S | c x = g}.Finite)
    (f : G →+ G) (onto : Function.Surjective f)
    (bounded : ∃ b, complexity {z : Vec k (n+n) |
      front z ∈ S ∧ back z ∈ S ∧ c (front z) = f (c (back z))} b) : Finite f.ker := by
  let R := {z : Vec k (n+n) | front z ∈ S ∧ back z ∈ S ∧ c (front z) = f (c (back z))}
  obtain ⟨x₀,hx₀,_⟩ := covers 0
  have fibres (x : Vec k n) : {z ∈ R | back z = x}.Finite := by
    apply ((finite (f (c x))).image (fun y ↦ Fin.append y x)).subset
    intro z hz
    obtain ⟨⟨h₁,_,eq⟩,hx⟩ := hz
    refine ⟨front z,⟨h₁,hx ▸ eq⟩,?_⟩
    rw [← hx]
    funext i
    exact Fin.addCases (fun _ ↦ Fin.append_left ..) (fun _ ↦ Fin.append_right ..) i
  obtain ⟨y,hy,small⟩ := constructibleRelation_exists_finite_fibre S ⟨x₀,hx₀⟩ R bounded
    (fun _ hz ↦ hz.2.1) fibres
  obtain ⟨g,hg⟩ := onto (c y)
  apply Set.Finite.to_subtype
  apply (small.image (fun x ↦ c x - g)).subset
  intro a ha
  obtain ⟨x,hx,eq⟩ := covers (a+g)
  refine ⟨x,?_,by change c x - g = a; rw [eq,add_sub_cancel_right]⟩
  change Fin.append y x ∈ R
  have a0 : f a = 0 := ha
  have first : front (Fin.append y x) = y := funext fun i ↦ Fin.append_left _ _ i
  have second : back (Fin.append y x) = x := funext fun i ↦ Fin.append_right _ _ i
  exact ⟨first.symm ▸ hy,second.symm ▸ hx,by rw [first,second,eq,map_add,a0,zero_add,hg]⟩

end DimensionGrowth
