(** Display the statement before printing the foundational assumptions.
    Print Assumptions alone does not show hypotheses before an arrow. *)
From Coq Require Import Reals.
Open Scope R_scope.
From Snitch Require Main Model Bridge Curved Speed Uniqueness Sweep
  Transform Shear Iteration Quotient Geometry Flow Glue Nonlinear.

Print Model.WinsWithin.
Print Model.FirstHit.
Print Model.Outward.
Print Main.SmoothCurves.
Print Main.GeometryStep.
Print Main.AnalysisStep.
Check Main.smooth_curves_of_two_lemmas.
Print Assumptions Main.smooth_curves_of_two_lemmas.
Check Main.nonlinear_example_for_every_speed.
Print Assumptions Main.nonlinear_example_for_every_speed.
Check Curved.example_half.
Print Assumptions Curved.example_half.
Check Main.witness_forces_contact.
Print Assumptions Main.witness_forces_contact.
Check Speed.unit_segment_sharp.
Print Assumptions Speed.unit_segment_sharp.
Check Speed.impossible_fast_target.
Print Assumptions Speed.impossible_fast_target.
Check Uniqueness.unique_hit_time.
Print Assumptions Uniqueness.unique_hit_time.
Check Geometry.straight_invariants.
Print Assumptions Geometry.straight_invariants.
Check Shear.turn_I2_zero.
Print Assumptions Shear.turn_I2_zero.
Check Shear.finite_polynomial_shears.
Print Assumptions Shear.finite_polynomial_shears.
Check Quotient.quotient_C2.
Print Assumptions Quotient.quotient_C2.
Check Iteration.picard_transport_limit.
Print Assumptions Iteration.picard_transport_limit.
Check Flow.flow_exists.
Print Assumptions Flow.flow_exists.
Check Transform.recover_graph_equation.
Print Assumptions Transform.recover_graph_equation.
Check Bridge.from_transport.
Print Assumptions Bridge.from_transport.
Check Bridge.tilted_graph_half_speed.
Print Assumptions Bridge.tilted_graph_half_speed.
Check Sweep.exact_graph_sweep.
Print Assumptions Sweep.exact_graph_sweep.
Check Glue.splice.
Print Assumptions Glue.splice.

(** The new results. Display the precise hypotheses along with each
    proof's foundational dependencies. *)
From Snitch Require AnalysisBase Average Initial InitialLip Mixed
  Coefficients Evolution Fixed SmallPDE Stack Analysis Consequences
  Boundary FastSweep Sharper.
Print Main.SmallGraph.
Print Main.Small.
Print InitialLip.SmallLipGraph.
Print InitialLip.SmallLip.
Print AnalysisBase.Reg.
Print AnalysisBase.JC.
Print AnalysisBase.GX.
Print AnalysisBase.GT.
Print AnalysisBase.Close.
Print SmallPDE.Estimates.
Print Analysis.TransformData.
Print Consequences.ExactBy.
Print Model.Admissible.
Print Model.Graph.
Print Curved.normalized.
Print Glue.Stage.
Check Average.avg_reg.
Print Assumptions Average.avg_reg.
Check Mixed.mixed_zero.
Print Assumptions Mixed.mixed_zero.
Check Initial.initial_transform.
Print Assumptions Initial.initial_transform.
Check InitialLip.initial_transform_lip.
Print Assumptions InitialLip.initial_transform_lip.
Check Coefficients.coefficient_bounds.
Print Assumptions Coefficients.coefficient_bounds.
Check Stack.stack_bounds.
Print Assumptions Stack.stack_bounds.
Check Evolution.frozen_exists.
Print Assumptions Evolution.frozen_exists.
Check Evolution.frozen_stable.
Print Assumptions Evolution.frozen_stable.
Check Fixed.field_fixed_point.
Print Assumptions Fixed.field_fixed_point.
Check SmallPDE.pde_solution.
Print Assumptions SmallPDE.pde_solution.
Check SmallPDE.pde_unique.
Print Assumptions SmallPDE.pde_unique.
Check Stack.stack_recovery.
Print Assumptions Stack.stack_recovery.
Check Analysis.transformed_data_control.
Print Assumptions Analysis.transformed_data_control.
Check Analysis.analysis_step.
Print Assumptions Analysis.analysis_step.
Check Consequences.small_graph_sweep.
Print Assumptions Consequences.small_graph_sweep.
Check Consequences.every_speed_small_graph.
Print Assumptions Consequences.every_speed_small_graph.
Check Consequences.every_speed_exact.
Print Assumptions Consequences.every_speed_exact.
Check FastSweep.fast_graph_sweep_sharp.
Print Assumptions FastSweep.fast_graph_sweep_sharp.
Check Sharper.graph_lower_bound.
Print Assumptions Sharper.graph_lower_bound.
Check Sharper.normalized_lower_bound.
Print Assumptions Sharper.normalized_lower_bound.
Check Sharper.near_optimal_sweep.
Print Assumptions Sharper.near_optimal_sweep.
Check Sharper.sharp_limit.
Print Assumptions Sharper.sharp_limit.
Check Sharper.every_speed_lip.
Print Assumptions Sharper.every_speed_lip.
Check Sharper.capture_subset.
Print Assumptions Sharper.capture_subset.
Check Analysis.smooth_curves_of_geometry.
Print Assumptions Analysis.smooth_curves_of_geometry.
Check Boundary.geometry_of_smooth_curves.
Print Assumptions Boundary.geometry_of_smooth_curves.
Check Consequences.geometric_boundary.
Print Assumptions Consequences.geometric_boundary.
