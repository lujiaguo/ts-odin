package ast

// Flow_Flag mirrors TypeScript's FlowFlags.
Flow_Flag :: enum u8 {
	Unreachable,
	Start,
	Branch_Label,
	Loop_Label,
	Assignment,
	True_Condition,
	False_Condition,
	Switch_Clause,
	Array_Mutation,
	Call,
	Reduce_Label,
	Referenced,
	Shared,
}
Flow_Flags :: bit_set[Flow_Flag; u16]

FLOW_LABEL :: Flow_Flags{.Branch_Label, .Loop_Label}
FLOW_CONDITION :: Flow_Flags{.True_Condition, .False_Condition}

// Flow_Node is one node of the control flow graph built by the binder.
//
//   Start                 node = the function-like container, or nil
//   Branch/Loop_Label     antecedents
//   Assignment, Call,
//   True/False_Condition,
//   Array_Mutation        node, antecedent
//   Switch_Clause         switch_statement, clause_start, clause_end, antecedent
//   Reduce_Label          reduce_target, antecedents (the reduced set), antecedent
Flow_Node :: struct {
	flags:            Flow_Flags,
	id:               u32, // used by the checker's flow type cache
	node:             ^Node,
	antecedent:       ^Flow_Node,
	antecedents:      [dynamic]^Flow_Node,
	switch_statement: ^Node,
	clause_start:     int,
	clause_end:       int,
	reduce_target:    ^Flow_Node,
}
