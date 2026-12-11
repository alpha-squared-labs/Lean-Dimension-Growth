/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Local

/-! The exponential-sum estimate in `Claim.nonsplitOrthogonality` on Zariski-open endpoint
domains. -/
public section
namespace DimensionGrowth.EndpointOrthogonality

/-- Constants in the open-endpoint estimate are fixed before the field, the
geometric frame, the displacement, and the additive character. -/
abbrev OpenEndpointOrthogonality := Claim.nonsplitOrthogonality

end DimensionGrowth.EndpointOrthogonality
